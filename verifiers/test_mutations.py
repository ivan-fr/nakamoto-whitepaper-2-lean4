"""Run each counterexample separately, with a freshly valid SHA manifest."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
COMMAND = {
    'python': [sys.executable, 'verifiers/verify_nakamoto_python.py'],
    'julia': ['julia', '--project=verifiers', 'verifiers/verify_nakamoto_arb.jl'],
}


def check(language, case):
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp)/'data'
        shutil.copytree(ROOT/'data', data)
        path = data/('section6_two_miner_nash.json' if case == 'payoff'
                     else 'section6_bellman_sandwiches.json')
        doc = json.loads(path.read_text())
        if case == 'payoff':
            doc['games'][1]['u_sm_sm'] = ['1','1']
        elif case == 'bounds':
            row = doc['sandwiches'][4]
            assert (row['alpha'],row['gamma']) == ('1/3','0')
            row.update(rho_lo='0.33334',rho_hi='0.33335',gap='0.00001')
        elif case == 'dual':
            doc['sandwiches'][0]['core'][4] = '-1'
        elif case == 'policy':
            doc['sandwiches'][0]['policy'][0][3] = 'M'
        path.write_text(json.dumps(doc))
        (data/'SHA256SUMS').write_text(''.join(
            hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n'
            for p in sorted(data.glob('*.json'))))
        proc = subprocess.run([*COMMAND[language],str(data)],cwd=ROOT,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if (proc.returncode == 0 or '[SHA256]' not in proc.stdout
                or 'AssertionError' not in proc.stdout or 'witness.' not in proc.stdout):
            raise RuntimeError(f'{language} {case} did not fail as expected\n{proc.stdout}')
        print(language,case,'rejected',flush=True)


if __name__ == '__main__':
    for lang in sys.argv[1:] or COMMAND:
        for name in ('bounds','payoff','dual','policy'):
            check(lang,name)
