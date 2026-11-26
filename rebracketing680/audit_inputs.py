"""Cross-check Lean literals against the primary data and the two replay libraries."""
import json,re,sys
from pathlib import Path
root=Path(__file__).resolve().parent
D=root/"lean/C7"
sys.path.insert(0,str(root/"python/node-selection"))
import selection as sel
loads=lambda f:json.loads(f.read_text())
bound=loads(root/"stronger/certificate.json")
prior=loads(root/"python/external/prior-library.json")
def expect(x,y,name):
    if x!=y:
        raise ValueError(name)
def definition(module,name):
    src=(D/(module+".lean")).read_text()
    match=re.search(r"^def "+name+r"\s.*?:= (.+)$",src,flags=re.M)
    if not match:
        raise ValueError("missing "+name)
    return match[1]
def tuples(text):
    return [list(map(int,t.split(","))) for t in re.findall(r"⟨([0-9 ,]+)⟩",text)]
for i,name in enumerate(sel.NODES):
    expect(tuples(definition("Data","left"+str(i))),[sel.DATA["nodes"][name]["left"]],name)
    expect(tuples(definition("Data","opts"+str(i))),[list(n+h+v) for n,h,v in sel.OPTIONS[i]],name)
for i,row in enumerate(prior["nodes"]):
    expect(tuples(definition("PriorData","l"+str(i))),[row["left"]],row["name"])
    expect(tuples(definition("PriorData","o"+str(i))),row["books"],row["name"])
    expect(row["books"][0],bound["nodes"][i]["book"],"published book")
expect(tuples(definition("Data","base")),[prior["base"]],"base profile")
for mode in bound["tables"]:
    expect(tuples(definition("Rebracket","atom"+mode)),bound["tables"][mode],mode)
for i,node in enumerate(bound["nodes"]):
    expect(re.findall(r"atom(15X|10|5)",definition("Rebracket","fs"+str(i))),node["factors"],"factor list")
    def tree(t):
        return "(.leaf "+str(t)+")" if isinstance(t,int) else "(.pair "+tree(t[0])+" "+tree(t[1])+")"
    expect(definition("Rebracket","t"+str(i)),tree(node["source_tree"]),"source tree")
labels="BNADOHV"
def words(line):
    return ["".join(labels[x] for x in w) for w in line]
expect([words(row) for row in json.loads(definition("Data","ruleWords"))],[bound["rule"][k] for k in labels],"S3b")
expect(words(json.loads(definition("Data","codeWords"))),bound["terminal"],"K4a")
base=loads(root/"data/base_c7.json")
for key,label in [("I0","main"),("X","aux"),("PH","ph"),("PV","pv")]:
    raw=definition("Geometry",label).split('"')[1]
    expect(list(map(int,raw.split(","))),base[key],key)
raw=definition("Geometry","pairs")
expect([list(map(int,x)) for x in re.findall(r"\((\d+),(\d+)\)",raw)],base["private_pairs"],"private pairs")
expect(definition("PriorData","publishedM"),bound["prior"],"Roehrig M")
expect(definition("Rebracket","certifiedM"),bound["cardinality"],"new M")
expect(definition("Rebracket","inan680"),(root/"novelty/inan-680-stage.txt").read_text().split()[1],"Inan 680 M")
expect(definition("Rebracket","inanM"),(root/"novelty/inan-700-certificate.txt").read_text().split()[1],"Inan M")
expect(definition("Data","bestM"),str(loads(root/"python/node-selection/winner-certificate.json")["M"]),"Tang-tree maximum")
print("Lean and replay inputs agree: base geometry, both libraries, source tables and trees, BPZ words and five integers.")
