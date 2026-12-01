"""Reproduce vector figures from the actual explicit edge lists and integer rows."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'code'))
from certificate import G,H,rows,signature,profiles
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import Patch
from collections import Counter
P=Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42,'savefig.facecolor':'white'})
# Deliberate planar layouts with corresponding central vertices aligned.
posG={9:(0,0),5:(-1.1,.85),6:(-1.1,-.85),7:(1.05,.85),8:(1.05,-.85),4:(2.0,1.25),0:(2.9,1.25),1:(1.55,-1.7),2:(2.3,-.75),3:(0,-1.35)}
posH={9:(0,0),5:(-1.1,-.85),7:(-1.1,.85),6:(1.05,.85),8:(1.05,-.85),4:(0,1.35),0:(0,2.15),1:(-2.05,1.35),2:(1.65,-1.7),3:(2.35,-.7)}
fig,axs=plt.subplots(1,2,figsize=(9,3.65),layout='constrained')
for ax,es,pos,name in zip(axs,[G,H],[posG,posH],['G','H']):
 deg=Counter(u for e in es for u in e)
 tri=[(u,v) for u,v in es if any(tuple(sorted((u,k))) in es and tuple(sorted((v,k))) in es for k in range(10) if k not in (u,v))]
 for u,v in es:
  x,y=zip(pos[u],pos[v]);ax.plot(x,y,lw=2.4 if (u,v) in tri else 1.5,color='#26758b' if (u,v) in tri else '#8b98a5',solid_capstyle='round',zorder=1)
 for u,(x,y) in pos.items():
  color='#e2a05b' if deg[u]==2 else ('#18546c' if u==9 else '#ffffff')
  ax.scatter(x,y,s=490,facecolors=color,edgecolors='#18546c',lw=1.2,zorder=2)
  ax.text(x,y,str(u),ha='center',va='center',color='white' if u==9 else '#132b39',fontweight='bold',zorder=3)
 ax.set_title(f'Graph {name}  |  triangle degree profiles {profiles(es)}',fontsize=9.3,fontweight='bold',pad=12)
 ax.set_aspect('equal');ax.set_xlim(-2.6,3.35);ax.set_ylim(-2.25,2.65);ax.axis('off')
fig.legend(handles=[Patch(facecolor='#e2a05b',edgecolor='#18546c',label='Degree-two vertex'),Patch(facecolor='#26758b',label='Triangle edge')],loc='lower center',ncol=2,frameon=False,bbox_to_anchor=(.5,.00))
fig.savefig(P/'graph-pair.pdf',bbox_inches='tight');fig.savefig(P/'graph-pair.png',dpi=220,bbox_inches='tight');plt.close(fig)
# Exact histogram of sizes, plotted as grouped matrix, multiplicities alongside.
sig=signature(rows(G)); keys=sorted(sig); arr=np.zeros((len(keys),12),dtype=int)
for i,(w,r) in enumerate(keys):
 for k in r:arr[i,k]+=1
fig,ax=plt.subplots(figsize=(7.4,7),layout='constrained')
cmap=ListedColormap(['#f1f4f7','#c0dce2','#65a7b6','#24778d','#12485c']);norm=BoundaryNorm(np.arange(-.5,5.5),5)
im=ax.imshow(arr,aspect='auto',interpolation='nearest',cmap=cmap,norm=norm)
ax.set_xticks(range(12));ax.set_xlabel('Edge-subset size $k$');ax.set_yticks([]);ax.set_title('Common exact coefficient signatures',loc='left',fontweight='bold',pad=11)
for i,(w,r) in enumerate(keys):
 if i==0 or w!=keys[i-1][0]:
  j=i
  while j<len(keys) and keys[j][0]==w:j+=1
  ax.text(-1.1,(i+j-1)/2,str(w),ha='right',va='center',color='#294657',fontsize=10)
  if i:ax.axhline(i-.5,color='#667987',lw=.65)
 ax.text(11.85,i,str(sig[(w,r)]),va='center',fontsize=7.5,color='#294657')
ax.set_xlim(-.5,13.25);ax.text(-1.25,-1.6,'$w$',ha='center',fontsize=10);ax.text(12.35,-1.6,'Count',ha='center',fontsize=9)
ax.spines[:].set_visible(False);fig.colorbar(im,ax=ax,shrink=.55,ticks=[0,1,2,3,4],label='$a_G(x,k)=a_H(\\phi(x),k)$')
fig.savefig(P/'coefficient-certificate.pdf',bbox_inches='tight');fig.savefig(P/'coefficient-certificate.png',dpi=200,bbox_inches='tight');plt.close(fig)
# Common total probability per weight, for illustration only; exact proof is separate.
x=np.linspace(0,np.pi/2,501); c=np.cos(x);s=np.sin(x);series={w:np.zeros_like(x) for w in range(0,11,2)}
for (w,r),n in sig.items():
 if not r:continue
 amp=sum((1j**k)*s**k*c**(11-k) for k in r);series[w]+=n*abs(amp)**2
fig,ax=plt.subplots(figsize=(7.5,3.2),layout='constrained');palette=['#184c63','#1d8492','#be6c39','#976bba','#64794b','#a54c68']
for (w,p),color in zip(series.items(),palette):ax.plot(x/np.pi,p,lw=1.8,label=f'$w={w}$',color=color)
ax.set(xlim=(0,.5),ylim=(0,1.025),xlabel=r'Circuit angle $\theta/\pi$',ylabel='Sector probability');ax.grid(alpha=.18);ax.legend(ncol=3,frameon=False,loc='upper center',fontsize=8.5);ax.set_title('Identical sector probabilities for G and H',loc='left',fontweight='bold');fig.savefig(P/'sector-probabilities.pdf',bbox_inches='tight');fig.savefig(P/'sector-probabilities.png',dpi=200,bbox_inches='tight');plt.close(fig)
# For a pure cycle of even length L, only the empty and full cycle contribute
# to the return amplitude; their cross term is the exact difference below.
fig,ax=plt.subplots(figsize=(7.3,3.15),layout='constrained')
for L,col in zip((4,6,8,10),('#184c63','#b85f3e','#358899','#805c9e')):
    ax.plot(x/np.pi,2*(-1)**(L//2)*(s*c)**L,lw=2,label=f'$C_{{{L}}}$',color=col)
ax.axhline(0,color='#78858c',lw=1,ls='--',label='Odd cycles')
ax.set(xlim=(0,.5),xlabel=r'Circuit angle $\theta/\pi$',ylabel=r'$P_{\rm Q}(0)-P_{\rm cl}(0)$')
ax.grid(alpha=.18);ax.legend(frameon=False,ncol=3,fontsize=9)
ax.set_title('Return-probability interference on cycles',loc='left',fontweight='bold')
fig.savefig(P/'cycle-interference.pdf',bbox_inches='tight');fig.savefig(P/'cycle-interference.png',dpi=200,bbox_inches='tight');plt.close(fig)
