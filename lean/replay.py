from pathlib import Path
import re
d=Path("lean")
names=(d/"check.sh").read_text().split("for module in ")[1].split(';')[0].split()
imports=[];body=[]
for name in names:
 lines=(d/(name+'.lean')).read_text().splitlines()
 stack=[]
 body+=['-- '+name,'section']
 for l in lines:
  if l.startswith('import '):
   if l.startswith('import Mathlib.') and l not in imports:imports.append(l)
   continue
  if l.startswith("namespace "):stack.append(l.split()[1])
  if l=='noncomputable section':stack.append('')
  if l.startswith('end '):assert stack.pop()==l.split()[1]
  body.append(l)
 body+=['end '+s for s in stack[::-1]]+['end','']
Path("Replay.lean").write_text('\n'.join(imports+body))
