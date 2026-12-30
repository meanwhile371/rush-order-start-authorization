"""Redraw the three manuscript figures from the accompanying checked CSV extracts.
Run python draw_figures.py in any folder with Python, NumPy and Matplotlib installed.
The viewing window in Figure 1 crops the bars, never the input calendars.
"""
from pathlib import Path
import csv, json, os
os.environ.setdefault('SOURCE_DATE_EPOCH','1798588800')
import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D
from matplotlib.colors import to_rgb
from matplotlib.ticker import FixedLocator
import numpy as np

ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data'
OUT=ROOT/'figures'
OUT.mkdir(exist_ok=True)
blue,steel,cream,amber,pink,violet=json.loads((DATA/'style.json').read_text('utf8'))['palette']
ink='#222222';dim='#505050';pale='#D2D2D2';white='#FFFFFF'
def light(color,alpha):
    return tuple(1-(1-a)*alpha for a in to_rgb(color))
W=5.25
mpl.rcdefaults()
mpl.rcParams.update({
    'font.family':'DejaVu Sans','font.size':9,'axes.labelsize':9.3,
    'xtick.labelsize':8.6,'ytick.labelsize':8.6,'axes.edgecolor':dim,
    'axes.linewidth':.6,'axes.labelcolor':ink,'text.color':ink,
    'xtick.color':ink,'ytick.color':ink,'xtick.major.width':.6,
    'xtick.major.size':3,'ytick.major.size':0,
    'font.weight':'normal','axes.titleweight':'bold',
    'mathtext.fontset':'dejavusans','legend.frameon':False,
    'legend.fontsize':8.6,'pdf.fonttype':42,'ps.fonttype':42,
    'svg.fonttype':'none','svg.hashsalt':'shop-rescheduling',
    'hatch.linewidth':.45,'lines.solid_capstyle':'round',
    'savefig.facecolor':'white','axes.facecolor':'white','figure.facecolor':'white'})
def load(name):
    with (DATA/(name+'.csv')).open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
def export(fig,name):
    # The physical size and typography are fixed for a single 5.25 in column.
    fig.savefig(OUT/(name+'.pdf'),metadata={'Creator':'Matplotlib','Producer':'Matplotlib','CreationDate':None,'ModDate':None})
    fig.savefig(OUT/(name+'.svg'),metadata={'Date':None,'Creator':'Matplotlib'})
    fig.savefig(OUT/(name+'.png'),dpi=420,metadata={'Software':'Matplotlib'})
    plt.close(fig)
def frame(ax,bottom=True):
    for v in ('top','left','right'):ax.spines[v].set_visible(False)
    ax.spines['bottom'].set_visible(bottom)
    ax.tick_params(axis='y',length=0)
    ax.set_axisbelow(True)
def dispatch():
    data=load('dispatch')
    c={r['policy']:r for r in load('example_costs') if int(r['due'])==131}
    assert len(data)==29 and set(c)==set('NWXR')
    fig=plt.figure(figsize=(W,4.12))
    left=.102; width=.869
    ax=fig.add_axes([left,.132,width,.775])
    frame(ax)
    ax.set(xlim=(79,115),ylim=(-.70,11.17))
    ax.set_xticks([81,84,90,96,102,108,115])
    ax.set_xlabel('Production time',labelpad=3.2)
    ax.set_yticks([]);ax.tick_params(axis='x',pad=3.4)
    style={'other':dict(fc=light(steel,.39),ec=steel,lw=.6),'target':dict(fc=blue,ec=blue,lw=.65),'rush':dict(fc=amber,ec=ink,lw=.6,hatch='///')}
    labels=['Continue all starts','Stand by on all machines','Hold machine 0 only']
    for i,p in enumerate('NWR'):
        y0=8.2-4.05*i
        lanes={0:y0+1.72,1:y0+.86,3:y0}
        ytitle=y0+2.54
        ax.text(79,ytitle,f'({chr(97+i)})  '+labels[i],weight='bold',va='center',fontsize=9.3)
        ax.text(115,ytitle,'Cost '+c[p]['total'],ha='right',va='center',fontsize=9.1)
        for m,y in lanes.items():
            ax.text(78.18,y,f'M{m}',ha='right',va='center',clip_on=False,fontsize=8.6)
            ax.hlines(y,79,115,color=pale,lw=.45,zorder=0)
        for r in data:
            if r['policy']!=p:continue
            m=int(r['machine']);y=lanes[m];s=int(r['start']);t=int(r['end']); role=r['role']
            ax.barh(y,t-s,left=s,height=.622,**style[role],zorder=2)
            if role=='target':
                mid=(max(79,s)+min(115,t))/2
                if m==1 and p!='W':mid+=.41
                ax.text(mid,y,'J4' if m==0 else 'J9',va='center',ha='center',color=white,weight='bold',fontsize=8.4,zorder=5)
        for x,ls in [(81,':'),(84,'--')]:
            ax.vlines(x,y0-.44,y0+2.11,color=ink,lw=.86,ls=ls,zorder=3)
    handles=[Patch(**style['target'],label='Window candidates'),Patch(**style['rush'],label='First rush operation'),Patch(**style['other'],label='Other work')]
    fig.legend(handles=handles,loc='upper center',ncol=3,bbox_to_anchor=(.5,1.002),
               handlelength=1.28,handleheight=.95,columnspacing=1.15,handletextpad=.55,borderaxespad=.5)
    export(fig,'dispatch')
def rights():
    raw=load('rights'); assert len(raw)==4
    rows=raw[1:]+raw[:1]
    fig=plt.figure(figsize=(W,2.31))
    ax=fig.add_axes([.185,.205,.416,.627]);bx=fig.add_axes([.682,.205,.283,.627])
    ys=[3.03,2.07,1.11,-.07]
    for curr in (ax,bx):
        frame(curr);curr.set_ylim(-.59,3.51);curr.set_yticks([])
        curr.axhline(.51,c=pale,lw=.7)
        curr.grid(visible=True,axis='x',color='#E0E0E0',lw=.5)
    ax.set_xlim(0,3.2);ax.set_xticks([0,1,2,3])
    bx.set_xlim(0,43);bx.set_xticks([0,10,20,30])
    ax.set_xlabel('Saving (%)',labelpad=3);bx.set_xlabel('States (%)',labelpad=3)
    for x,v in [(.083,'Window'),(.39,'Mean cost reduction'),(.821,'Strict gains')]:
        fig.text(x,.925,v,ha='center',va='center',weight='bold',fontsize=9)
    for a,r in enumerate(rows):
        y=ys[a]
        pt,lo,hi=map(lambda f:float(r[f]),('pt','lo','hi'))
        n,k=int(r['n']),int(r['win'])
        ax.text(-.13,y,r['window']+('×' if a<3 else ''),va='center',ha='right',transform=ax.get_yaxis_transform(),weight='bold' if a==3 else 'normal')
        ax.hlines(y,lo,hi,color=blue,lw=1.35)
        ax.vlines([lo,hi],y-.11,y+.11,color=blue,lw=.9)
        ax.plot(pt,y,marker='D' if a==3 else 'o',color=blue,ms=5.45)
        bx.barh(y,k/n*100,height=.42,color=amber,ec=ink,lw=.5)
        bx.text(100*k/n+1.4,y,f'n={k}',va='center',ha='left',fontsize=8.6,weight='bold' if a==3 else 'normal')
    export(fig,'rights')
def deadlines():
    raw=load('deadlines')
    rows={(int(r['size']),r['family'],int(r['ms']),r['score']):r for r in raw}
    assert len(rows)==24
    fig=plt.figure(figsize=(W,4.53))
    axes=[fig.add_axes([l,.125,.34,.766]) for l in (.25,.629)]
    for i,(ax,mode) in enumerate(zip(axes,('obj','strict'))):
        frame(ax)
        ax.set_xlim(-6.35,8.45);ax.set_ylim(-.60,13.02)
        ax.set_xticks([-6,-3,0,3,6]);ax.set_yticks([])
        ax.grid(axis='x',color='#DEDEDE',linewidth=.5)
        ax.axvline(0,color=ink,lw=.9,ls=(0,(3,2)),zorder=1)
        col=[blue,violet][i]
        for j,(n,f) in enumerate(((20,'S1'),(20,'S2'),(40,'S1'),(40,'S2'))):
            y0=12.5-3.48*j
            if not i:
                for xx,tt in [(-.68,str(n)+'×10'),(-.33,f)]:
                    ax.text(xx,y0-1,tt,va='center',ha='left',transform=ax.get_yaxis_transform(),fontsize=8.6,weight='bold' if '×' in tt else 'normal')
            if j<3:ax.axhline(y0-2.74,color=pale,lw=.68)
            for ix,ms in enumerate([10,50,200]):
                y=y0-ix
                if not i:ax.text(-.053,y,str(ms),ha='right',va='center',transform=ax.get_yaxis_transform(),fontsize=8.6)
                r=rows[n,f,ms,mode]
                pt,lo,hi=[float(r[k]) for k in ('worst','lo','hi')]
                assert lo<=pt<=hi
                ax.hlines(y,lo,hi,color=col,lw=1.25,zorder=3)
                ax.vlines([lo,hi],y-.125,y+.125,lw=.92,color=col,zorder=3)
                ax.plot(pt,y,'s' if i else 'o',mfc=white if i else col,mew=1.1,mec=col,ms=4.42,zorder=4)
    for x,tt in [(.066,'Size'),(.151,'Set'),(.214,'ms'),(.421,'Packet receipt'),(.798,'Full return')]:
        fig.text(x,.951,tt,ha='center',va='center',weight='bold',fontsize=8.7 if x<.24 else 9.4)
    fig.lines.append(Line2D([.015,.973],[.915,.915],lw=.68,color=dim,transform=fig.transFigure))
    fig.text(.602,.019,'Minimum saving against three baselines (%)',ha='center',va='bottom',fontsize=9.1)
    export(fig,'deadlines')
if __name__=='__main__':
    dispatch()
    rights()
    deadlines()
