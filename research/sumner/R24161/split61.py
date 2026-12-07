from pathlib import Path
from collections import defaultdict
import re,subprocess,sys,concurrent.futures
p=Path(__file__).resolve().parent
def split():
 f=p/'ThreeForest11.lean';s=f.read_text()
 if 'theorem Y' not in s:return
 head,body=s.split('theorem Y',1);head=head[:head.index('open Digraph')]+head[head.index('open Digraph'):]
 groups=defaultdict(list);levels={}
 for text in re.split(r'(?=^theorem Y)',('theorem Y'+body).split('end Sumner.Round61')[0],flags=re.M):
  if not text:continue
  ids=list(map(int,re.findall(r'\bY(\d+)\b',text)));level=1+max((levels[i] for i in ids[1:]),default=-1);levels[ids[0]]=level;groups[level].append((ids,text))
 owner={};allfiles=[]
 for level,entries in sorted(groups.items()):
  batch=[];size=0;parts=[]
  for item in entries:
   if size>=21000:parts.append(batch);batch=[];size=0
   batch.append(item);size+=len(item[1])
  if batch:parts.append(batch)
  for j,part in enumerate(parts):
   name=f'ThreeBlock{level:02}_{j:02}';deps=sorted({owner[i] for ids,_ in part for i in ids[1:]});allfiles.append(name)
   (p/(name+'.lean')).write_text(''.join('import '+d+'\n' for d in deps)+head+''.join(t for _,t in part)+'end Sumner.Round61\n')
   for ids,_ in part:owner[ids[0]]=name
 f.write_text(''.join('import '+d+'\n' for d in allfiles))
def compile_level():
 levels=defaultdict(list)
 for f in sorted(p.glob('ThreeBlock*.lean')):levels[f.stem.split('_')[0]].append(f.stem)
 for level,files in levels.items():
  print(level,len(files),flush=True)
  with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
   list(ex.map(lambda n:subprocess.run(['bash','build61.sh',n],check=True,cwd=p.parent),files))
if __name__=='__main__':
 split()
 if '--build' in sys.argv:compile_level()
