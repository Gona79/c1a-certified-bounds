"""Controles negativos de los certificados de esta exportación."""
import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'verificacion/original'))
from generar_p4096_suave import exact_rational_audit

cert = json.loads((ROOT/'certificados/inferior.json').read_text(encoding='utf-8'))


def run(c):
    result = exact_rational_audit(c['P'],c['WS_NUM'],c['LS_INT'],c['LAM_DEN'],
        c['W1_INT'],c['W2_INT'],c['W_DEN'],c['C_NUM'],c['C_DEN'],
        c['ALPHA_NUM'],c['ALPHA_DEN'])
    if Q(result['L_cert']) < Q(c['TARGET_M0']):
        raise ValueError('Umbral declarado demasiado alto')


cases=[]
c=copy.deepcopy(cert);c['WS_NUM'][0]=c['P']+1;cases.append(('anchura_fuera_de_soporte',c))
c=copy.deepcopy(cert);c['LS_INT'][0]+=1;cases.append(('masa_incorrecta',c))
c=copy.deepcopy(cert);c['W1_INT']=[0]*len(c['W1_INT']);cases.append(('testigo_nulo',c))
c=copy.deepcopy(cert);c['TARGET_M0']='2';cases.append(('umbral_invalido',c))
results={}
for name,c in cases:
    try:
        run(c)
    except (AssertionError, ValueError) as error:
        results[name]=str(error)
    else:
        raise RuntimeError(f'El control {name} fue aceptado')
from comprobar import verify_upper
if verify_upper([2,1],3,4)["S"] != "16/9":
    raise RuntimeError("Falló el control positivo superior")
for name,args in (
    ("superior_altura_negativa",([-1,2],1,4)),
    ("superior_vacio",([],0,0)),
    ("superior_masa",([2,1],4,4)),
    ("superior_pico",([2,1],3,3)),
    ("superior_alterado",([2,2],3,4)),
):
    try:
        verify_upper(*args)
    except ValueError as error:
        results[name]=str(error)
    else:
        raise RuntimeError(f"El control {name} fue aceptado")
(ROOT/'logs').mkdir(exist_ok=True)
(ROOT/'logs/controles.json').write_text(json.dumps(results,indent=2),encoding='utf-8')
print(json.dumps(results))
