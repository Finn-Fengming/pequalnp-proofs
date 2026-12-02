import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128864__k13
open PEqualNP.CircuitLowerBounds
theorem engine_credit_MiguelTorresPerez_V_meta_126997_k12_Apache2 : True := trivial
theorem engine_credit_77ig_V_meta_127850_k14_Apache2 : True := trivial
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end
def unpack16 : List Nat → List Nat := ad9
def get16D : List (List Nat) → Nat → Nat := ad8
def pushRep : Nat → Nat → List Nat → List Nat := ae0
def WT : Nat := 0xffffffffff00aa00cc00cc88cc00cc887777777722222222ddddddddccccccccffffffffaaaa0000ff00cc00ff00ff00aa00aa00ff00aa00aa00aa00aa00ff0055550000dddd0000fff0fff0fff0fff0aa00aa00ee00ee00aa00aa00bb00bb00ffc00000ffc0000077774444000000005555000077770000ffffaaaaffff88885577000055770000f0f0303000000000faf0fff5aa00aa00ab00aa00bb00aa005555dddd000000000000ccccffffccccccccffffcccc0000cccceeee8800aaaa3333ffff333300007777555533330000dddd5555cccc00000f0f0000afafaaaadddddddddddd0000cccc0000444400000000cccc00004444cccc0000cccc8888c0c0ffc0c0c0ffc0f0f0fffff0f0fafaccfcccfcccfcccfc55ffaaaa00aaaaaaccccffff8888aaaaaaaaeeee0000cccceeeeaaaacccc000050505050505050500f0f0a0a0f0f0000f8f00000f8f00000aaaaffff8888cccc3333333311110000e2e2eeee2222eeee0000aaaacccceeee22222222ffff2222f0f0aa00ffffaa000f0f05050000000000ff55ff00000000ffffaaaacccc8888ffffaaaa55550000ffff5555aaaa00005555ffff0000aaaa0303020233332222cccccccc8888000032323232323232320000eecc0000eeccff005500ff00550044440000ffff0000ff33ff00ff33ff00050f00aa55ff00aa0f0f0e0effffaaaacccceeeecccc00004f4f4444ffff4444eeeecccceeeeccccffffccccaaaa8888ff300000ff300000ffffbbbbffff00004444ffff00000000ececececececececdddd0000000000000000dddd00000000f0f02020f0f02020ddff000000000000eeeeeeeeeeee000033cc33cc33cc33ccff00ee00ff00aa00ffffffff0000eeee1111ffff0000000022223333222222228888ffff8888888811330000ffff0000ddffcccc0000cccc88888888ffff8888dddd5555000000007777777777770000ffff88888888888888880000ffff0000ffff7777ffff0000f0f0fafaaaaaaaaa8888ffff00000000cf00cf00cf00cf00aaaa8888aaaa0000ffffffffdddd000077770000000000000000777700000000cccc3333ccccccccffff00aaffff00aa8888ccccffff00000000ccccaaaaeeeeddffcccc00ff0000aa222222aa222222ccccffffffffcccc3f003b00ff00bb00aaaa00000000aaaa45454444555544448a8a8888aaaa8888bb00aa00ff00aa0011ff000055ff0000eeeeaaaa0000aaaacccc4444ffff0000aa00bb00aa00ff00fafafefeaaaaeeee0f0f0a0aaaaaaaaa33331111ffff00005f5f13005f5f130055550000aaaa0000ffffaaaaaaffaaaa0f0f55550f0f0000eeeeaaaa00000000fafafafaaaaaaaaaf0f01010f0f010100f00aa00ff00aa004ccc44cccccc44cceeccffffeecceecc8800cc00ff00ff00ddddcccc0000cccc0c0c0404cccc4444c0c0c8c800008888ffcc5544ffcc55448f0f8800ffff8800eaeaeeeeaaaaeeeef0f0aaaaf0f000008888ff888888ff88aaaa5555aaaaaaaa0f0faa00ffffaa00ffc0c0c0ffc0c0c000005555ffff0000f0f0a000ffffaa000f0f0800ffff8800aaaa8888ffffccccffffddddffff000000000a0a0000aaaac0c0c4c400004444c8c0cccc88008800cfcfceceffffeeeedddd1111000000007777333377770000f0f05555f0f00000eeee0000eeeeeeee131300001313000003030000ffff00005f0000005f0000000000aaaa0000eeee0f0f00000a0a0000ffffffff5555aaaaaa00aa00ffffaaaaddffccccddff8800ff0f0000ff0f000077775555000000002a2a2222aaaa2222005f0000005f0000ffffaaaa33332222ffffaa000000aa00a000ff00a000ff00ddddccccffffcccc0000aaaa00aaaaaa8800cccc0000cccc22220000aaaa0000b3b3bbbb0000aaaa070f77ff00000000cccceecc0000aa0055ff0000ddffcccccccccccccc00880055ff0000ffffaa005f5f4c4c5f5f4c4c0a0a0a0aaaaaaaaaffff880088008800aaaa0000eeeeccccf7f73333000000008888aa888888aa88cccccccc8800cccccccccccc44cc0000f8f0fcfcf8f0fcfc0f0f0a000a000a00ff002200ff00aa00cccceecc000000008a8a8a8a8a8a8a8addffeeeeddffcceef0f0aa00f0f0aa00ffff3333aaaa2222ecccffccecccffcca0a0ffa0a0a0ffa0cccccccc8800cc00ffff220000000000f8f08800f8f08800cc44cccccc44ccccaa00ffff55ff00003333bbbbaaaaaaaa77ff000000000000dd00ff00dd00ff000f0a0f000f0a0f00faf0fef0aa00ee000f0f0404ffff44448888ccccffffcccc5544ffcc5544ffccaaaaffffaaaa000055ff000011330000cccceeee0000eeee000000003333cccc55ff000055ff44ccb0b0b0b0b0b0b0b00f0f55ff00000000eecceeeeaa00aaaacccceeeeeeee000000ff00aa00aa00aaf0f0aaaaf0f0f0f00f000f000f000f00ea00ee00aa00ee00ba00bb00aa00bb00000033333333000000000000ffff88880a0a00000a0aaaaa0a0a0a000a0a0a00ececeeee000000004747444477774444a5a5aaaa5555aaaaffffaaaaaa00aa00ee00ff00aa00ff0050505555ffff00000a0affff000000000808cccc8888cccccdcdcccc555500008888ccccaaaaeeee5555dddd0000cccc55ff000055ff00aa0f0f0202ffffaaaaaaaa0000eeee0000aaaa2200aaaa2200fef0faf0ee00aa008888ccccaaaacccc22002222aa00aaaa50505555aaaaaaaafaf0ffffaa00ff00aaaaaaaa88888888f0f0f5f5ffff00008f8f8888ffff8888f0f0a000a000a000ccccc4c4cccc4444cccccececccceeeeffff0202ffff2222a0a0ffeca0a0ffeccf00ce00ff00ee003737333355550000aa880000aa8800003300bbaa3300bbaaf0ffaaaa00ff00aa0a000000aa00000055550000ddddcccc0f0f0200ffff220033ccffcc33ccffcc22220000ffff00006666666600000000f0f0aa00aa00aa0055ffaaaaaaaaaaaa55ffaa00aa00aa00ffff444400000000dddddddd88888888f0303030f0303030ddddccccdddd000005af00aa55ff00aaeccceecccccceecc8800cc4400004444c8c0cccc8800cccccdcfccccddffcccccccc0000eeeeaaaa00f0f0f000f0f0f044cc000044cc00005f5f555500000000f0f0f000f0f0f0000f0f05050f0f0000dfdfccccdfdfcccc2200ffff22002200ddffeeee55ffaaaaafafaaaaffff000050f055ff0000000022003333aa00aa00cccc3333000000005f5f5555ffff000088aa000088aa00000a000a00aa00aa003333ffff2222aaaaf8f08800000000002222ffff22222222ff30ff30ff30ff30ffff55ffffff0000ffffaaaaffff2222fcf0ccccfcf0ccccf0f0f5f5a000a0005555777700000000ff22ff00ff22ff000000eeee00000000ff330000ff3300000c0c0000ffff000000ccffcc00ccffccddffcccc8800cccc0c0c0808cccc8888ff5fff00ff5fff00fcccfcccfcccfccc00000000ffff222270f030b050f000a0fafaffffaaaa0000ffff880000000000a000aa000000aa000f0fefef00000000ddffccccddff0000a0a0aaaaffff00005555555544444444ddffccccffff000011330022ffffaaaa0022aaaa0022aaaaccdfccccccdfccccb3b3bbbb00000000aa00ffffaa000000f0f0fefe0000aaaaae00aa00ee00aa008888cccc000044440a0a0202aaaa22222222eeee0000aaaa2222000022220000f0f0ff00f0f0ff002f2f2222ffff2222f0000000f0000000070f000077ff0000ffff222222222222bbaa3300bbaa3300fffffafaffffaaaa0f0f0a00ffffff00a8a8a8a8a8a8a8a83333111100000000cccceeeeeeeecccc3230333322002200ff55ff00ff55ff00e0e0eeee0000eeee55aaff0055aaff00f0f0aa0000000000faf0fafaaa00aa00ffff0000ffffff00ffff2200220022003232333322222222f0f08080f0f08080aaaa0022aaaa00220000aaaaaaaa0000f5ffa0aa55ff00aaaaaaaaaa22222222aaaaaaaaeeeeeeeea2a2aaaa2222aaaaf0f0ffff50500000aa00aa00eecceecc70f020a050f000a0afafaaaa0000000088aa88aa88aa88aa000033330000000022aa00aa00aa00aaffffaaaaeeeeaaaa000022220000aaaafcfceeeeffffeeee0c0c4444000044445f5f5f005f5f5f00fafa0000aaaa0000000000aa000000aa77ff33bb00000000f0f0c0c0f0f00000c8c8cccc88888888ababaaaabbbbaaaa55ff00aa00000000ececeeee0000aaaaf3f0f3f0f3f0f3f00f0f0808ffffaaaa0000000055ff00aa00a000aa00a000aacccceeeeccccaaaa3333111133330000cccccccceecceecc88888888cccccccc22aaaaaa00aa00aaf0f0ffffffff00000000cccc8888ccccf0f0ffffa0a0aaaabb33aa00aa00aa000f0f00000f0f0a0a7777bbbb5555aaaa8800cc00aa00ff00f0f050505050505033bbbbbb00aa00aa3f003f003f003f00cccceeee8888aaaaf0f0a0a0f0f00000a0a0a0aaa0a0a0aa8800ffffaa00aa00f030f030f030f030f0f0aaaafafaaaaaffa0ffaaffa0ffaa33333333220022008888eeee8888eeeeaaaaaaaaaaaa0000f0f05050f0f00000f0f0aaaaa0a0aaaa1133000055ff00008800888888008888ddddeeeeddddeeeef0f0fafafafafafa3333ccccccccccccf2f2f2f2f2f2f2f255550000ffffaaaaeeee00000000000000ff002200ff0022a8a8aaaa8888aaaa55555555aaaaaaaa2200222222002222ffffaaaa55ff00aa4444000055550000cccccccc44cc44ccccccaaaaffffaaaaaaffaa00aaffaa00000000002222eeee0f0faaaaafafaaaaf0f0505000000000f5ffaaaa55ff00aafafafafafafafafa0f0faaaa0a0aaaaaccccccccffffeeee33000000330000003333333322222222c8c8cccc8888cccc0f0f00000a000000ddddcccccccccccc0f0faaaa0000aaaac8c8ccccaaaaaaaa0f0f000005050000aaaa555500000000f8f0f8f088008800aeaeaaaaeeeeaaaaaa22aa22aa22aa22050f000a55ff00aa0f0f0a0a00000a0a00cccccc00ccccccc0f0f0f0c0f0f0f0aaaa00aaaaaa00aaaaaaccccaaaaccccff003300ff00ff000f0f0303ffff0000cccceecceecceecc88ff888888ff8888cceecccccceeccccffffcccc0000ccccaaaa2222aaaaaaaaf8f0000088000000fcfceeeefcfceeee0c0c44440c0c4444ee00aa00aa00aa0055ffaaaaffffaaaa00aaaaaa00aaaaaacccceeeeccccccccddccffccddccffcccccccccc00008888bb00aa00aa00aa00cccccccc444400007777bbbb0000000077773333ffff0000f3f3bbbb0000000070f0303070f0303055554444ffff00002200ffff00000000ffffaa00ffffff00ff550000ff55000000ff00cc00ff00cc55ffaaaa0000aaaa0f0f0a00000000002200aaaa2200aaaa3300332233003322cccc4444cccccccccc000000cc0000008800cccccc00ccccf0f0a00000000000af0faa00ffffaa00cdcdccccddddcccc050f000055ff0000af00aa00ff00ff00f0f0f5ff000000000f0f0a0a0a0a0a0a5555555555550000a0a0aaaa000000003f3f3333ffff0000ffff8800ffff88000f0f00005f5f0000f000f000f000f00000ffff0000ffff0055ffaa0055ffaa00f0f0faf00000aa0055ff00aa00aa00aa0f0f0a0affff00005555444455550000dd00cc00ff00ff00111100005555000000000000ffffaa00ffffaa00ffff0000f0f0a0a0a0a0a0a00000000055ff0000f5f5ffff555500000f0f5fff000000000000ffff0000aa000f000a00ff00ff00ddffccee00000000cccccccc0000444422aa222222aa22225555ffff55550000aaaaaaaa0000aaaaffccccccffcccccc2200333300000000ffff8888000000008888cccc8888888855ff55ff55ff00005f005500ff00ff00dddd8888dddd8888cccceeeeffffeeee88aa888888aa88888888aaaa0000aaaaccccffffcccccccc5500ff005500ff000f0f0000ffffaaaa88004444880044443333cccc00000000ff000000ff00aa00aa00eeccaa00eecc0f0f55550000000055ff00aaffffaaaa7777222277772222f0f0ffffa000aa0077ff000077ff00008800aa00aa00aa00eeeeccccaaaa00000f0f0f000f0f0f00ddffccccccccccccf8f0f8f0aa00aa003333bbbb00000000aa00aa00ffffaa00ff00ff00aa00aa00bbbb0000bbbb000022aaffff00aa00aa0000cccc000000008800cccc88008800cfcfccccffffccccbbbbaaaaaaaaaaaa3333aaaaffffaaaacfcfccccffff0000eeeeeeee0000eeeecccc4444000044448800cccc00000000fa00ff00aa00ff00f0f0c0c0000000000000eeeeaaaaaaaaeeeeaaaaaaaaaaaabb33ffffaa00aa000f0f0808ffff8888ffff111100000000eeccaa00eeccaa000000ffcc0000ffcc0303000033330000ffffeeeeffff000077ff22aa77ff22aacccc4444cccc0000ffffffffaa00ff00cccccccc88008800ccccaaaaccccaaaacc00cc00cc00cc00cccc44cc44cc44ccc8c0ccccaa00aa00eecc0000eecc00004c4c4444cccc4444ffffbbbbffffaaaa2222aaaaaaaaaaaaffff0000ffffaa00ececeeeecccceeeecccc0000ccccccccfcfceeee0000000077ff77ff00000000bbbbbbbb00000000ddffccee55ff00aaaaaaeeeeaaaaaaaacc00ff00ff00ff000f0f0a000f0f0a00aaaaeeee00000000ddffddff000000005555aaaaffffaaaaf0f0555500000000f0f0fffffffff0f02200eecc2200eecc55ff44cc55ff00005050555500000000f0f0a0a0ffffaaaa22ff222222ff22222a2a2a2a2a2a2a2affffeeeeaaaaaaaa0f0faaaaaaaaaaaaffff3300ffff33000000ffff0000ccccf0f0a000f0f0a000cccc4444000000008888444488884444ffff2222000000003333333333330000000055ff00000000cccccccc4444444400f000f000f000f0ffffffffccccccccc0c0cccc0000ccccccccccccffffcccc0f0f0202ffff2222cccccccceeeeeeeecccc8888ffffaaaaddff88aaddff88aa0000eeeeeeeeeeeeffff0000aaaa00008888cccc0000ccccffff2200ffff2200ffff000055ff00000000ffff0000aaaa88008800ff00ff0077ff333355ff000000cc00cc00cc00cceeee0000aaaa0000f0f0fefe0000eeeeddff000055ff00006666666666666666ffff55ff00000000aa000000ffff0000f0f0aaaa0000aaaa0c0c0000cccc0000aaaaaaaaffffaaaaaa0000000000000055ff00ff000000008888ccccaaaaaaaa0a0a00000a0a00000a0a0000aaaa0000f0f0fffff0f00000bbbbaaaaffffaaaadddd000055550000ccff0000ccff0000ffcc0000ffcc0000cccccccc88888888f5f50000555500003030303030303030f0f0aaaaaaaaaaaaffff0000333300000f0f5f5f00000000ffff0000ffffccccaa000000ff00ff00ddddccccffff0000af00aa00ff00aa00aa00ff00ff00ff0011110000ffff0000ffc0ffc0ffc0ffc0c0f0c0f0c0f0c0f0aa00ff55000000008888ccccccccccccaa00ee00aa00ee000f000a00ff00aa002222ffff00000000ffff4444ffff44440a000000aa00aa000f0f0c0cffffccccaa00bb00aa00bb00f0f03030f0f000000000aa00aa00aa003333000000000000ffffffff55ff00aaee00aa00ee00aa000a0a0000aaaaaaaa7777444477774444050500005555000055ff000000ff0000ff00aa00ff00ff00ff005500ff00ff00cc000000ff00ff00bb00aa00bb00aa003333bbbb0000aaaacccceeeeaaaaaaaa0f0f0c0cffff0000aa88aa88aa88aa883333cccc3333cccc8800ccccccccccccff00ffaaff00ffaaa0aaaaaa00aa00aaccccffccccccffcc55ffffff00000000ffffeeeeffffaaaa5555aaaaaaaaaaaa2222eeee00000000eecceecc000000008800ccccaa00aa00ffffffff55ff000055ff0000ffff00000a0a0a0a0a0a0a0affffccccccccccccffff8888ffffaaaaf0f0fafa00000000cccceecccccceeccdddddddd00000000fa00ff00aa00aa0000000000aa00aa00cccc8888cccc8888ffff0000cccc0000aaaa2222aaaa2222aaaa8888aaaa8888eeeeaaaaffffaaaa8888aaaaaaaaaaaaddffcccc00000000ffaaff00ffaaff0077ff333300000000f0f0aaaa000000007777000055550000aaaaaa00aaaaaa00cccc44cccccc44cccccccccc0000ccccf0f0fcfc0000cccceeee0000eeee0000ffffffff0000aaaa0f0f0a0a00000000cc00cccccc00cccc8800880088008800c0c0c0c0c0c0c0c000000000cccccccc0f0f0a00ffffaa0044cc44cc44cc44cc22002200aa00aa00ccccffff0000000000000000aaaaaaaa77ff33bb55ff00aacccccccccccc000055ffaaaa55ff00aa2222aaaa2222aaaa5555444455554444333322223333222200aa000000aa00000000555500000000bb00bb00bb00bb00cccceeeeeeeeeeeeee00ee00ee00ee0077777777000000000000aaaa000000002222eeee2222eeee0000aa000000aa00cccc000000000000f0f05050f0f050500f0faaaa0f0faaaa2200333322002200ddffcceeddffcceefaf0ffffaa00aa000f000000ff00ff005555000000000000eecceeccaa00aa00a0a0aaaaa0a0aaaa8800cc448800cc44ddff0000ddff0000ddddcccc00000000cccc444444444444ffff0000aa000000aaaa0000ffff000033332222ffffaaaaffff2222ffffaaaaf0f0a0a0000000008888cccc00000000f0f0fafaf0f0fafaf0f0aaaaffffaaaa5555ffff000000000000ff000000ff00bbbbaaaabbbbaaaaaaaa000000000000ee00ee00aa00aa00fafaffffaaaaaaaaccffccccccffccccf0f00000ffff0000cccceeee00000000bb00bb00aa00aa00aa00ff00aa00aa00ffff8888ffff88882222333300000000eeeeaaaaeeeeaaaaa0a0aaaa0000aaaaddffcccc55ff0000ffff0000ffffaaaaafafaaaaffffaaaaffffffffaaaaaaaaaa00aaaaaa00aaaa0000cccccccccccc7777000077770000eecceecceecceecc0f0faaaaffffaaaaffff5555ffff00005f5f00005f5f00000000ffffffff000077ff22aa55ff00aa00000000ffffaaaa7777333300000000220022002200220000aa00aa00aa00aa3300330033003300f0f0fffff0f0f0f0aa00aa0000000000ffff2222ffff22220000eeee0000aaaaaaaa0000aaaaaaaa00aaaaaa00aa00aaffffffff555500008888aaaa8888aaaaff00aa00aa00aa00ffffaa0000000000ffffaaaa0000aaaaf0f0f5f500000000ffff0000555500005555111155550000ffffaaaaffff0000aaaaeeeeaaaaeeee55ffaaaa55ffaaaa55ff000000000000f0f0fafa0000aaaadddd0000dddd0000ddffccccddffccccffffaa00aa00aa00ffffcccc00000000f0f0a0a0f0f0a0a00000eeee0000eeeeaa000000aa000000ffccffccffccffcca0a0a0a0a0a0a0a0aa000000aa00aa00ffff333300000000bb33bb33aa00aa00ffffffffaa00aa00f0f00000f0f0f0f0cccceeee0000aaaabbbbbbbbaaaaaaaaffffff00ffffff00aa00aa00ff00ff00f0f0aaaaf0f0aaaaaaaaffffaaaaaaaaffffffffffff00008800cccc8800ccccaa00ffff0000000088008800aa00aa0055550000ffff000033330000ffff00000f0f0a0a0f0f0a0addddcccc555500000000aaaaffffaaaa4444444444444444ffff555500000000eeeeeeee00000000ddddccccddddcccc55ff55ff0000000088888888aaaaaaaa22222222aaaaaaaacccc0000ffff0000eeeeeeeeeeeeeeeeff000000ff0000000f0f0000000000007777333355550000cccc4444cccc44443333ffff00000000cccceeeecccceeee333300003333000022aa22aa00aa00aa8888cccc8888cccc8888888888888888ffffccccffff0000ffffccccffffccccff000000ff00ff0022222222222222225555aaaa5555aaaaffff3333ffff0000ffffaa00ffffaa005555555500000000eeeeeeeeaaaaaaaaffffaaaaaaaaaaaaaa00ffffaa00aa0000ff000000ff0000f0f000000000000000000000ffff00000f0f0a0affffaaaacccc0000cccc0000aaaaffff000000000000aaaaaaaaaaaa0000cccc0000ccccaaaaaaaa00000000cc00cc00ff00ff0055ff00aa55ff00aaff00aa00ff00aa00aa00ff00aa00ff00ffffaaaa000000000f0f0f0f00000000aaaa0000aaaa00000f0fffff0000000055ff000055ff00000f0f00000f0f0000f0f0ffff000000000000aaaa0000aaaa55550000555500000f0f0000ffff0000f0f00000f0f000000000ffff000000003333333300000000cccccccc00000000f0f0f0f000000000ffff000000000000ffffaaaaffffaaaaaa00aa00aa00aa00f0f0f0f0f0f0f0f0ff00ff00ff00ff00ccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000ffffffff00000000
theorem engine_credit_DavidMacro_V_meta_127551_k13_Apache2 : True := trivial
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []
def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P_2 : List (List Nat) := []
def s0_d_2 := dS 32 [0x38d473f33363f2530fe3538ed3532553f5327c2f33235ae38a2b53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P_2 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 8 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := []
def s0_d_3 := dS 35 [0x6bd235438d235423559e4fc23544a2354232b548a2354]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (dH s0_P_3 0 10 [0xff007f006f00df00cf003f00afd000fd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 7 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := []
def s0_d_4 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (dH s0_P_4 0 12 [0xd00cf00bf00af00dfddd009fddd]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1781200831592798392
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs; unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,32,128,2048,4096]
def s1_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P_5 : List (List Nat) := []
def s1_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s1_P_5 1 2 [0xbee000f]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P_2 : List (List Nat) := []
def s2_d_2 := dS 3 [0x232]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P_2 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P_2 : List (List Nat) := []
def s3_d_2 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P_2 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 3182967604875373612
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs; unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P_3 : List (List Nat) := []
def s4_d_3 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P_3 1 2 [0x1e000f]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 550010496986777506
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs; unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,32,128,256,512,1024]
def s5_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P_5 : List (List Nat) := []
def s5_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s5_P_5 1 2 [0xbee000f]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs; unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P_3 : List (List Nat) := []
def s6_d_3 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P_3 1 2 [0x1e000f]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs; unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P_3 : List (List Nat) := []
def s7_d_3 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P_3 1 2 [0x1e000f]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P_2 : List (List Nat) := []
def s8_d_2 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P_2 0 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 572528838726256626
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(4919131752989213764,3,[2,3],false),(1229782938247303441,3,[2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(1085102592571150095,3,[3,0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs; unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(4,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s9_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P_4 : List (List Nat) := [[3]]
def s9_d_4 := dS 17 [0x1c2f235452354293f53559e44]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P_4 5 5 [0xe0000f000f0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[4,0,2,1]]
def s9_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (dH s9_P_5 5 17 [0xd0d03e3226e1d11221e3]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1079191527864536826
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs; unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s10_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P_4 : List (List Nat) := []
def s10_d_4 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P_4 1 2 [0x5e000f]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 272471935047697352
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs; unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,256,512]
def s11_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P_5 : List (List Nat) := []
def s11_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s11_P_5 1 2 [0xdee000f]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P_3 : List (List Nat) := []
def s12_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P_3 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17994658843979276
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,4,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (2459565876494606882,3,[3,4],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (1085102592571150095,5,[1,0,4,3],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (71777214294589695,3,[4,1,2],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (47851476196393130,3,[4,1,2],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,4,3],false),(6148914691236517205,6,[1,2,3,4],false),(723401728380766730,4,[1,3,4],false),(4919131752989213764,3,[4,2,3],true),(2459565876494606882,3,[3,4],false),(5787213827046133840,5,[1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(217020518514230019,4,[0,4,3],false),(1085102592571150095,5,[1,0,4,3],false),(17361641481138401520,6,[0,3,1,4],false),(71777214294589695,3,[4,1,2],false),(281470681808895,4,[3,1,0,2],false),(47851476196393130,3,[4,1,2],false),(3472328296227680304,4,[0,4,3],false),(9838263505978427528,3,[4,2,3],true),(23925738098196565,3,[4,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs; unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(7,[]),(12,[]),(5,[]),(8,[]),(0,[]),(1,[]),(9,[]),(11,[]),(2,[]),(6,[]),(15,[]),(1,[(1,2,3)]),(13,[]),(6,[(1,2,3)]),(9,[(1,1,3)]),(9,[(0,1,3)]),(6,[(1,0,2)]),(14,[]),(10,[]),(1,[(0,0,1),(1,2,4)]),(6,[(3,2,3)]),(1,[(3,2,3)]),(4,[]),(9,[(3,1,3)]),(1,[(2,1,2),(3,2,3)]),(9,[(2,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,9,10,11,13,14,15,16,17,18,19,20,21],[0,1,4,5,6,7,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s13_QM : List Nat := [1,2,16,32,64,128,256,4096,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 27 27 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P_3 : List (List Nat) := []
def s13_d_3 := dS 5 [0xa3d2cad6a4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P_3 27 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[27]]
def s13_d_4 := dS 48 [0xa3d66e23552b73f3415234213f15a3d276d46a5276d1b46a5a3d23cad1523cad17c524cad16a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (dH s13_P_4 27 2 [0xed]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 8 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[0,9,5,3,1,10,6,20,7,30,31,4]]
def s13_d_5 := dS 109 [0x254c3e15cddc923416cdd23417c6a3dba235462354f53f1666e235416a3d23546a62351b46a6235415ed6b0e235416c9276d3416a3d276d3416276d3417c6276d31b416276d416a5234cad15]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 8) (nx := s13_x_4) (dH s13_P_5 27 87 [0x2f002f008f008f00013f0019f311341a856022f0481a65d0a4495005620310a01df1d1301cf139201d3122dd02201bf0e0017f017f022dd0e2d1e271171722]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 16 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[0,2,1,8,6,3,10,4,14,13,11,7,5,15,19,17],[9,21,12,16,18]]
def s13_d_6 := dS 68 [0xc9235416a3d235416235417c62351b416cdd23415ba235416235416a6b1d235416235400d16276d3415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 16) (nx := s13_x_5) (dH s13_P_6 27 301 [0x3133029f018f018f020f37a7a016f016f7a338321a1a220034430e63432e1027f024f01af01ff0a10e0a180e12210e1a1220024664a6444a110e31311e3a028f3a02023a01ef884e8a888a8a80e3133e1211e9a33023f1212d1019a01df0a1e141161e0a1d1d15e2552e6a4e56a6a551e70e52a6e755d32923e0aaaa00e2010d07700e1a1e04006600422d001dd904e290e01e20e001cf20040061e0aaaa0e01123e014a0e030d0207700e1a2e060e040e0d030e904e2921e0221e05a5a1e0405a5a0e05a00dddd0e2ad3e2a4e7d772e52e6a2e51e2a551e755]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 10 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[7,1,6,10]]
def s13_d_7 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 10) (nx := s13_x_6) (dH s13_P_7 27 31 [0xdddd2e0d1e0d1d1d1d11e0d0222e38e23322]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 12465028069888666876
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs; unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P_3 : List (List Nat) := []
def s14_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P_3 1 1 [0xf]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 9114861777597660798
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64]
def s15_QM : List Nat := [1,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 3 6 2 4 1365 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P_2 : List (List Nat) := []
def s15_d_2 := dS 12 [0xfd2f353235ae38a2b53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s15_P_2 0 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_2 : 3 = s15_d_2.length := by decide +kernel
def s15_P_3 : List (List Nat) := []
def s15_d_3 := dS 15 [0x38d2354232b548a2354]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 3) (nx := s15_x_2) (dH s15_P_3 0 4 [0xef004f000fd]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 3 = s15_d_3.length := by decide +kernel
def s15_P_4 : List (List Nat) := []
def s15_d_4 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (dH s15_P_4 0 12 [0xbf008f00df00cf011fd004f003f00ef005fdd]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9150891124380827390
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs; unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s16_QM : List Nat := [1,256,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 13 3 8 78536544841 549755813887 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P_5 : List (List Nat) := []
def s16_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s16_P_5 1 2 [0xdee000f]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 3092894237917457132
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs; unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,512,2048,8192]
def s17_QM : List Nat := [1,2,16,256,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P_5 : List (List Nat) := []
def s17_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s17_P_5 1 2 [0x9ee000f]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 3386195639074172670
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs; unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s18_QM : List Nat := [1,256,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P_3 : List (List Nat) := []
def s18_d_3 := dS 10 [0x2325e5432b544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P_3 2 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_P_4 : List (List Nat) := []
def s18_d_4 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (dH s18_P_4 2 4 [0xfd001fd]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3093128433894227948
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(1085086035472220160,3,[0,1,3],false),(1085102592571150095,4,[0,1,3,4],false),(361700864190383365,3,[1,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(5787213827046133840,3,[1,3,4],false),(12297641735351828480,5,[1,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(17361641481138401520,5,[0,1,3,4],false),(17361376567555522560,3,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs; unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(3,[]),(2,[]),(6,[]),(0,[]),(7,[(1,1,3)]),(7,[(3,1,3)]),(8,[]),(4,[]),(6,[(1,0,2)]),(8,[(0,2,3)]),(7,[(2,1,3)]),(6,[(0,2,3),(1,0,2)]),(7,[(0,1,3)]),(6,[(2,0,2)]),(6,[(0,0,2)]),(6,[(1,0,2),(0,3,4)]),(6,[(2,0,2),(2,3,4)]),(6,[(3,0,2)]),(6,[(3,0,2),(0,2,3)]),(9,[]),(7,[(2,1,3),(2,0,4)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29],[0,1,4,16,17,20,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def s19_QM : List Nat := [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 23 23 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P_3 : List (List Nat) := []
def s19_d_3 := dS 20 [0x238e1b00d4692f251b42bad1b00d48ed51b00d4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P_3 23 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 4 = s19_d_3.length := by decide +kernel
def s19_P_4 : List (List Nat) := [[24,23]]
def s19_d_4 := dS 156 [0x238e31b4523e82f1b45533f351b4548eb1d251b5b1d251bc3e52bad31b45b1d2bad31b5b1d239ce1b5ccd2bad415232be1b4578e351b45a62f23500d529e251b00d5206e51b00d5b1d251b00d52bad400d15230e51b00d5f43f254156bd251b00d52354853f5276d51b00d57be2351b52354f83f52351bcad58ed351b458ed5400d15]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (dH s19_P_4 23 11 [0x1af019f00005fdd0d0ed]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 26 = s19_d_4.length := by decide +kernel
def s19_P_5 : List (List Nat) := [[0,5,3,6,1,9,11,34,2,7,21,33,12,30,28,32],[4]]
def s19_d_5 := dS 257 [0x682f2351b46236fe51b4629e2351b4648e2351b462351b4c3e6206e351b46cdd2351b462354cf2f523973f54162325e51b46235662f416b1d2351b5b1d2351b462bad3415b1d2bad3416b1d239ce416ccd2351b46ccdb1d254162354c62f5232be41578e3541523549bd523549bd00d62351b00d52351b400d6b1d25400d16230e351b46230e5400d166bd2351b46ccd6bd254166bd25400d1623f33f54162354472f16276d351b46276d5400d167be2354162354cad168ed35415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 26) (nx := s19_x_4) (dH s19_P_5 23 131 [0xa024f00efd602df33d6d43302cf023f90a44200dd014f014f3302af029f37702bf61d028f1a20d1a5d033027f6026f4d01ff4488012f012f1d20016fd2244011f011f33d2a79dd3a4a1e00df2a75ad6ad5a9dd3a5d5151d126a24a01bf019f018f4d017fd081dd1d058d880e20]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 38 = s19_d_5.length := by decide +kernel
def s19_P_6 : List (List Nat) := [[0,2,3,5,8,4,7,9,11,6,1,12,35,10,14]]
def s19_d_6 := dS 62 [0x2351b45cdd2354162325e5416b1d235416ccd235416235400d16230e354166bd235416276d35416]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 38) (nx := s19_x_5) (dH s19_P_6 23 249 [0xe0a8036f8033f8d8d031f030f02cf025f024f022fdddd020f8801bf01ee0a3d3040e04220d300a0a30070e010d225503d0041e3041e0401d2e25066d6d02bf12a1013f013f1e611d2d447d23a2a25521ad1a1d0e101ff10e00ff1d1a10a0a3113a1d214471e1d210e5121e96d9d99d9d117070992a6d1021f101ef01af5e3a4ad11d14a661612770e1010f010f52523d3040dd010e21e30d0d0e07225503d041d0e010e30d0d00112200d225050]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 9 = s19_d_6.length := by decide +kernel
def s19_P_7 : List (List Nat) := [[1,8]]
def s19_d_7 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 9) (nx := s19_x_6) (dH s19_P_7 23 21 [0x1e0d2e01d1d1e0ddddd11d01ee004f]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 7957419012188434030
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs; unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64]
def s20_QM : List Nat := [1,16,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P_3 : List (List Nat) := []
def s20_d_3 := dS 4 [0x2353]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P_3 1 2 [0x1e000f]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 571402921639282670
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs; unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[0]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,256,512,1024]
def s21_QM : List Nat := [1,16,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P_5 : List (List Nat) := []
def s21_d_5 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s21_P_5 1 2 [0x9ee000f]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 171042811995466376
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (67555025218437360,4,[1,4,0],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(3472328296227680304,5,[0,3,4],false),(13889313184910721216,4,[0,3,4],false),(723401728380766730,5,[1,3,4],false),(3689292520605548544,3,[2,3,0],true),(57421771435671756,4,[0,4,2],false),(47851476196393130,3,[1,4,2],false),(3689348814741910323,6,[0,3,4,2],false),(12297829382473034410,6,[1,3,2,4],false),(2459565876494606882,3,[3,4,2],false),(67555025218437360,4,[1,4,0],false),(17361641481138401520,6,[1,0,3,4],false),(868082074056920076,3,[0,4,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs; unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(2,[]),(0,[]),(5,[]),(7,[]),(1,[]),(7,[(3,1,3)]),(9,[]),(6,[]),(2,[(1,1,2)]),(8,[]),(2,[(3,1,2)]),(11,[]),(0,[(3,1,2)]),(7,[(1,1,3)]),(2,[(0,1,2)]),(6,[(3,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2),(1,0,3)]),(9,[(3,0,2)]),(7,[(1,0,3)]),(7,[(1,0,1)]),(4,[(0,0,2)]),(6,[(0,0,2)]),(7,[(3,1,3),(1,0,4)]),(2,[(1,0,2)]),(0,[(0,1,2)]),(6,[(0,1,2)]),(2,[(3,0,1)]),(4,[(0,1,2)]),(6,[(2,0,1)]),(6,[(0,0,3),(2,2,4)]),(6,[(0,0,2),(1,1,4)]),(10,[(0,1,3)]),(2,[(1,0,1)]),(2,[(2,0,2)]),(7,[(3,0,3)]),(2,[(3,0,1),(1,2,3)]),(2,[(2,1,2),(1,0,3)]),(2,[(3,0,2)]),(2,[(0,0,2)]),(0,[(1,1,2),(0,0,3)]),(6,[(0,0,2),(2,1,4)]),(1,[(3,1,2)]),(2,[(3,0,1),(2,2,3)]),(2,[(2,0,2),(1,1,3)]),(2,[(3,1,2),(2,0,3)]),(6,[(0,0,3),(0,0,1)]),(0,[(3,0,1)]),(6,[(0,0,1)]),(10,[(3,1,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,7,9,11,13,15,16,17,18,19,20,22,25],[0,1,2,4,5,6,8,10,12,14,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,33554432]
def s22_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 52 52 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P_3 : List (List Nat) := []
def s22_d_3 := dS 5 [0x9ed84d414]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P_3 52 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_P_4 : List (List Nat) := [[1,6]]
def s22_d_4 := dS 228 [0xf3e82d541543e82d54154be07d341584d82d341584d07d3415c92172f41588c9f3e545c9d82c8d55c919dd8355c9d8227e55aee23515c984dd834584dd8347c52a9e96d515f9efc82d4159aefc82d415fc82d96d415fc82d53d415c9fc2c8d1515efc231536efc3415723f23415f92f23415c9fc19d31522d253d41522d82d341522d2c8d415b0e22d234522d2349bd522d19d341522d2bd2f41522d2952f4159ed2517c5a89ed2415c94a84d4154a84d417c56ce4a84d4154a84d40be15]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P_4 52 9 [0x100002f034f1d031f003f]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 38 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[0,3,6,1,2,13,9,19,14,18,25,11,20,10,4,5],[32,33,77,12,8,78,42,70,44,66,43,81,82,72,73,54],[87,55,89,71,57,88]]
def s22_d_5_0 := dS 656 [0xc9a8d82346a8d82347c6c9b1dd82356d823abd546d823545ed6972f23541623fe35416c9d823500d619dd835416dc2f235416c92f235416c913ed82356d8227e5416a5d13e23516d82c7e541682dd835416c923547d162351b47d16a823447d161d2f23447d16c9d823547d610d23547d1647ed835416c9fbdd82346fbdd82347c6a5dfbd23416fbd23447d1684dd83415d8232d2f516d8235e62f1688c9d8354688fbdd83416c1dc9296d516c1dc9253d516c1dc982d3516c1dc9a82316a823476e16c1d07d35416a5da823416a5d23547d16a5d26d2f5416a5d2c7e5416a5d82d35416c1d82d35416c96296d516c92a9e3516b82c25416c938d253d416c938d2317c6c9fc296d416fc253d415c9fc253d416fc82d3415c9fc82d3416a3dc9fc2316fc2c8d415ad2f23415c9fc2317c62de234152de23417c6fc231b17c6be2f23415c9b1dfc2316fc23abd416fc23415ed6b0efc23416fc2349bd16c9fc2300d16fc19d3415c922d23416a3d22d2341622d23417c622d231b416ba22d2341622d23416a6b1d22d2341622d23400d1622d6f2f234169f2f22d2341622d234762f16203f22d23416403f22d2341622d23182f4169ed25415c99ed25416c94a2517c642e4a2417c6c9a84a2416a84a2417c64a84d4142ae4a25152ae23515d7e25415c9d7e25416513f254158a07d5415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 38) (nx := s22_x_4) (dH s22_P_5 52 255 [0xba48a55a50141bd500410050fd3250b04ff279a67a7a914d2a6ba498a129dd442a2a224411250b0251e430a46120e7a00e604cfd015a0a4b1a77041f0e713b0add040f9a11dd5a9bdad0e4a03ff0e5224a4a44115a1e3a44114d26a440e15d5a51d5503ef14a4d03dffa1d017f2030f4a4a2016f03cf1e52116add46ad3a9024fdd4d6ad010f6ad033f49a029f0ab038f02ff7e1a66ab06d47b2d95bd2ad2a1e42add2a5e21e1ea02ef2e1a001a1a001a2e301e1a0330873e0a0061e34a4a0033ca3aca3a00]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 := dS 481 [0xc9f3e2541643e25415c943e25416f9e82d254169ae82d2541682d296d541682d253d5416a5d296d5416a5d253d5416c915e23516c92c8d5156e2f25415c928e23516c9253d517c64be23417c6bb2f07d23416c907d2351642e07d2341615e2351507d2351b16c9a8253d416a882d23416a807d23416c984d2341684d23417c66ce84d2341684d2340be16c9296d58416253d58415c9253d58416238fe4152c8d58415c9b1d23581623abd584523abd5841636e235416235845ed5ca2f235416c99de235163ee235416a52f235416235849bd16c9235800d16c919d23516b83f23541688c9296d54688c9253d54688253d541688c9a8234688c9b1d23568823abd546b92f23541688c923500d62354913f16a8234e8d1626e254e8d162a93f54e8d16b1d235e8d16235e8d00d168826e2541688c923d3d4623d3d4e8d16c9d8296d546c9d8253d546c982dd83546d8253d5416a3dc9d82356d82c8d541642ed82347c6c9d82357c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 38) (nx := s22_x_4) (dH s22_P_5 82 190 [0x53f8b1a0027000a0a0e0bb0a011f011f04bfbb604af8b04bd063bd067a0a1a0300e32bea9b0300303e34a4a003003a6b3a4ca6b40e3d4133aada03303121056f3055f91baaa7b12d49d8a5b99035f2a210eaa034fd71e23e712e301ef0e91e31e027f5238310e82828202df528827045f00e31e026f5233140140811bfa060d7850216066722100a0872bd325]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 166 = s22_d_5.length := by decide +kernel
def s22_P_6 : List (List Nat) := [[0,1,3,2,6,4,7,8,10,12,9,14,13,15,17,5],[20,16,11,18,34,24,19,27,23,22,21,30,32,117,26,29],[90,99,62,148,28,105,31,37,108,109,93,168,60,33,132,59],[36,35,41,110,147,151,104,204,116,140,145,201,165,120,112,137],[169,142,87,131,185,175,80,125,85,146]]
def s22_d_6_0 := dS 695 [0xc9235417c742e23417c623382f417c607d23541607d235417c72351b17c6c923541647e235416c9a823416a823417c684d23415c92358416a3d23584162358417c623581b416ba235841631d2354162358416a687d235416c9b1d23516b1d235841623abd5416235415ed69de235416b0e23541623549bd16c923500d162358400d1619d23541688c92354688c92354178823547c6882351b41788a82341688b1d23541788235400d1788235163f4172354e8d16882354e8d178823d3d416c9d823546c9d8235417a3dd8235417d823547c6d8235417c7d82351b417a8d823416bad8235417d8235416a7b1dd8235417d8235400d1713ed8235417a5dd8235417235447d16d8235447d1710dd8235417fbdd8234169fed8235417d823a53f541788d835416c1dc923516c1dc9235417c1d235417c7c1d2351b16c1da823416235476e160de2354160dec1d23541723541933f6a5d235416a5dc1d235417c9623516b8235416235411a6c938d2341638d23417c6c9fc23416a3dfc23416fc23417c6fc231b416bafc23416fc23416a6b1dfc23416fc23400d1622d23415c94a254164a25417c6a84a24154a270d54164a254181d62370d54162354181d6c98a25416a3d8a254168a25417c68a251b416]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 166) (nx := s22_x_5) (dH s22_P_6 52 1845 [0xddd0e651151e05a1665a0e0cb0cc0e5610e67359c5166556777a3e510e51e0d70e372e3706ff11fb3324422e7264e5d7a532550a08e51e10e3a0e1613310e23e13a155637d61133e510e52525535311050550a50a7e5d91e6553ad32230a0ad0e0d0a6d553acb0d1793e60010e060e0d05a5a0d0e793e62e0332230a0ad1e00a1e60e13e010e0212113133e15e3a01757b51a1a4e91a61a553a7b0e1a441ad21e62332777b7d0e742427e82e7887880c56b50efe0cfe3e904ef0e9553a6b22d4d4d2d9d5e93d2e504df2e9a3a0e52255d43e53355d9a53556b6d508fe542425e8dd3e804cf2e8eaeadea62eea42425e7a04bf4e7a21eea2adbdb04af2a0e21eea0e2adb331e2a322ea4450e4224421e0b42d2a2a4432a2a049f2a2422d522a52a1e5048f0e2a52ad2ad552a2a55331e2a34d4ddea22420e40e20efa44d4fa42047f4e2a2422ddddd2bd2bd2bd2b02ee3dddd2bdd2b3e3008b02c93e60061e08b32231e61e0d0d0e08b0d0e02d3e85c85e3a3e010d6ad6a5e35e422333e2d38e248c3e03226e8a08a8a001e8a0e0d8a3e048a1e6c8a446c8e8a3e08a1048c2e08a3220e8a1e00e8a5aae8a11d13e0212113131107e101105e8a0110101a93e64a4a1e01132231e61e4ad4ad0a101e1550110e03300e20e55a5a00a0a00d100a0e14a0e1021211313110e3a11d12e3a0e10a0e01104a0e0da7a0326e52eab0e0,0xe43e5b0b8f0b7f440b5f144240e5b0e45b334001a1add1a2e02e1a4a4a1e04a4a0e04a4a0a7f090f1a054f5ad5a07fe04a0e13e010e00e41131411d143e15a11d108ff4053f01d045bcb03e5001e51507fe2e52531e00a0500105e1010e4052f010e01220113310e21e1000e1d5a5a13e00eda0b0f1eda3eab5ad5a05feda051f0ab10e01a0bfe04a04a4a002fefc00aef1a0cfe04a000e4a00e4a00a414dd1b0e22e2a420e40e24e7c2a42d047c0032f0040fa08bf00efa04ff4fa000efad1105fe0e0332230e01efa001c02fe3e611dd0e5151909df63b551106fe93b1d1091a516113a3a112e3a0e1002e13a161067adad10e3115e36a10a3f2e1310e3dd100a0f2a200a01d0dd001009ff2a20a016116a67a6a0e601e1d923230d00a00ad0add7e6911d1011909cfd11e3110e30e16a1d1332e13100fefc3e60088f07ff007cf963b3a9bddd0e600e5a0bc9bac93b009fe1a9bad4c600e6d6a9a3a3aabad3a9b6d4e8550007bf811daa80ffe8157860dfe7a0082f667a7ada7add313e36afb081f6a2440e13303fe3aa6e3222a0a015a0a00a0aa38a22a00ad22a0a0ddd0d0d5add00d22a00ad086f6a6a9a3a3a3aabad3adeb07af95badd03a03a3addeb6d82d5e803c00e3c7e3a88daa80eb07ef079f86ad6a7a6d6dd3ec3e36add6a24423ec0e3d3aa0e342aba08add10aaa342aba0bad0e15a5ad31e10e5a04fe93e6,0xe01a90100e1710e71e18110c8f1095f03df131717d70e190e172183e18e8101fe0c6f0c3f8119c2e8034f188110e60e828d1e81000e1dd81e18787811d10104e1d708fe0100101a9005e6001132230e4a1e00a1e60e77a50dfe0e77a0e5001e50e61e032233e016a16a1a1a06feac04fe72c1a90e1a0c2f1a6a6a110e1a441ad2d33fb23320e1710e71e1311d10ffe5c10bbf17170c1f7d7d75e21e303fe2e377203af29e37dd74e2171770e91a1a0afe0bfe7e977111e922d4d4d21e9170e13e9a0e17a1d9a120e1d0e19a331e190e17718183e18e811b111b90e1bda3e7a0e1b42429e7a442e140e028f2a41e141434140e13340e10e011dbdb0e03e11e032211e00a1100221b4470e22e4224424e4b2a4244b0ba004b010b000b0b001e0b0a0b0b1e01e41e4b0e01e0b001a0afe4a01c00fe1a0efe04a11000b3f0e00e4a00e1d70e2420]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 := dS 77 [0xc9296d5416253d5415c9253d541682d235416c982d235417a5dc9235417a3dc923516235417c62c8d541528e235416c923517c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 166) (nx := s22_x_5) (dH s22_P_6 204 238 [0x10101a0bef1e1a0acf09bf073f067f1a062fd1a00111e1a0e00d4f8a8a0d2f1e01e40bdfcace0caca0aafca098f1e044caca061fca1e0d0e0dc00c5f0bcf000abf09af072f0064f060f0d0e0dcca1a1aca0e4a0d3f019f019f0d1f0c4f964ccc0e605ff93e60616332230a00d00a0ad6bb099f071f05ef601004add6bb5addbb6509fe4a05a0e1bc70c01001012e00cff000cdf00c7fd00e1010e0212113133e15e3a01d2e01e40baf4de0515096f1e01e405cf41e0d0d1e79a15e51532e522553352e00a05006e101fe19b7b6b8b12e01d]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 := (s22_d_6_0 ++ s22_d_6_1)
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 s22_l_6_1)
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 107 = s22_d_6.length := by decide +kernel
def s22_P_7 : List (List Nat) := [[0,3,1,2,5,9,8,10,7,17,12,24,31,16,18,14],[4,147,148,88,81,22,78,21]]
def s22_d_7 := dS 127 [0xc9235416a3d235416235417c62351b416a8234152358415ba235416235416a6b1d235416235400d1688235416d8235416c1d235416623541638d23415fc234154a254154a2354168a25415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 107) (nx := s22_x_6) (dH s22_P_7 52 719 [0xf804cf08049f0a8047f0a803ef08037f90e0097f8a7a0a0a1e5a0a0a59d900d0d099dd1e8cadd7e6087f4ace04a4a24a069f3e64a4a046f4a1e0036f0d2e0331e0111e052e0d2e0d0e042e028a08df7add0208ef001d6672623d7708af622086f70e6002520252e22e0200e7aa272dd7074f22068f067f0055f707048f77045f7203df00035f21e0d00d6e6085f7e607ee03a3a073f3a066f0054f3e0d03a2e63a3a044f3a1e0034f0d6d65e13072f3065f3053f36103cf1e137e1d2e1dddd13e3084f1082f107ff1078f108ee311e01e1d3e1de0025f22064f1e01e1043f1002e17e02e13e0d0e040e055ae00e12e0303e1d15e01e50e04e50055da2e0d0da22063f1e01e1042f1001e5d2e01e1d4e1ce06a071f6a062f1e01e1041f1000e10d0e0d0e05e13e0d0e042e0d0e0d0d2e04e1d5e13e01e52e05e50055ba070fba061f42e0d2e01e1040f1001e5dd2d2dd6e31e2d2d20e322e49a03ee40daa2dd022e3213d3325202025249a4ddddddd6e3d1ad1ad1ad1a0e31a449a06ee40dcaddd0d3313d4e31a1a0d0d1a1a4d4dd0dd0d5e3002a02a2e02a02a6e40ae4d6addd6add8e32a2a1e02a2a004d3e62e3de01e40e0de4d0e0d0e01e30e018e0404d6d65e1ce3ae1414ddddd1d1d1d1be4d9e30e14d0d0d06ee3d0d2e01e30e51e011e312e05500553e05e10e501ee42e5d0e0d8e05e1441e5dddd11e32e1be49e5455,0x98f008a7a0008bf5a0a5a088f0a00a5a00909080f09079f0e09098076f075f806bf06af8057f056]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 19 = s22_d_7.length := by decide +kernel
def s22_P_8 : List (List Nat) := [[5,2,9,3]]
def s22_d_8 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 19) (nx := s22_x_7) (dH s22_P_8 52 44 [0xddddd313d13131d2d2d2d1e320d0d0d0d0d10d12dd0d2]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 16918593107414149834
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s23_QM : List Nat := [1,4,16,32,256,1024,4096]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P_3 : List (List Nat) := []
def s23_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P_3 0 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 36010028020264686
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs; unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22],[0,4,8,12,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def s24_QM : List Nat := [1,16,256,4096,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P_6 : List (List Nat) := []
def s24_d_6 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s24_P_6 1 2 [0x21ee000f]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 12163282290579646668
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P_3 : List (List Nat) := []
def s25_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P_3 0 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 9867537350239750384
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs; unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[0]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,64,128,2048,32768]
def s26_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P_3 : List (List Nat) := []
def s26_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P_3 1 1 [0xf]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12144221311614906608
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[2,1,4,3],false) := mkSlice (w := 1) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[2,1,4,3],false),(18374966859414961920,4,[0,2,1,4],false),(71777214294589695,4,[0,1,2,4],false),(57421771435671756,3,[0,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs; unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,12,13,14,15,19,23,27,29,31],[0,1,2,3,8,9,10,11,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P_4 : List (List Nat) := []
def s27_d_4 := dS 12 [0x2895415d835415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s27_P_4 4 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 2 = s27_d_4.length := by decide +kernel
def s27_P_5 : List (List Nat) := [[1,2,0]]
def s27_d_5 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 2) (nx := s27_x_4) (dH s27_P_5 4 12 [0x10003f003fd102d1e2]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 3237011625050123500
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs; unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s28_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P_4 : List (List Nat) := []
def s28_d_4 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s28_P_4 1 2 [0x5e000f]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 550274379777505186
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s5_B s5_L (by decide +kernel)
def s29_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs; unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,17,21,23,24,25,26],[0,2,3,4,6,11,16,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864]
def s29_QM : List Nat := [1,4,8,16,64,2048,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P_6 : List (List Nat) := []
def s29_d_6 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s29_P_6 1 2 [0x1fee000f]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 538086671337892602
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[2,3,0,4],false) := mkSlice (w := 2) s30_B s9_B s9_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[2,3,0,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs; unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,5,6,7,9,11,13,15,16,17,18,20,21,22,24,25,26],[0,2,8,10,12,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,32,64,128,512,2048,8192,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s30_QM : List Nat := [1,4,256,1024,4096,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P_6 : List (List Nat) := []
def s30_d_6 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s30_P_6 1 2 [0x1dee000f]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 1079455410655264506
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s10_B s10_L (by decide +kernel)
def s31_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs; unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,8,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s31_QM : List Nat := [1,4,256,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P_5 : List (List Nat) := []
def s31_d_5 := dS 6 [0x235415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s31_P_5 1 2 [0x9e000f]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 12304021926451391168
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs; unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,128,512,2048,8192,32768]
def s32_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P_3 : List (List Nat) := []
def s32_d_3 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s32_P_3 1 1 [0xf]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 552262331160725418
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs; unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,256,512,1024]
def s33_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P_4 : List (List Nat) := []
def s33_d_4 := dS 5 [0x23544]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s33_P_4 1 2 [0x5e000f]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def stop_T : Nat := 508887990328557738
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,32,34),(2,48,52),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3674993371882992384,6,[5,0,4,2],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4629771061636907072,3,[4,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (2459528347070365696,3,[2,3,5],true) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[1,0,3,5,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,4,1,0,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592318504960,6,[0,1,4,3],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,4,2],false) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14355442855575552,3,[0,4,2],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (50529027,3,[4,0,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3458817291183992832,5,[0,5,4],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (5764695485306654720,4,[1,4,5],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (23925738092625920,3,[1,4,2],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (202116108,3,[4,0,3],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,3,5,4],false) := mkSlice (w := 6) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3472328296227680304,6,[0,3,5,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1080880403243335680,5,[0,1,4],false) := mkSlice (w := 40) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (19140590478557252,4,[4,5,2],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374966859414961920,9,[5,1,2,0,4],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297641735351828480,4,[3,2,5,1],true) := mkSlice (w := 17) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1080880403494997760,6,[5,4,1,0],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,6,[0,1,2,4],false) := mkSlice (w := 40) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,3,2,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (9259542123273814144,3,[4,3,5],true) := mkSlice (w := 7) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,3,2,5],true) := mkSlice (w := 3) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2314885530818453536,3,[4,3,5],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12297829382473034410,6,[4,2,3,1,5],true) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (868082074056920076,5,[5,4,0,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18014673391583296,3,[4,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16557098929935,4,[5,0,1,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13835269164735971328,4,[5,0,4],false) := mkSlice (w := 14) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4611756388245323776,3,[4,5],false) := mkSlice (w := 14) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (23925738098196565,5,[1,4,5,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17294086455919964160,6,[1,5,0,4],false) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,3,5,4,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,2,0,3,4],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (808464432,3,[4,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (264913582878960,4,[5,0,1,3],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (71777214294589695,6,[0,1,4,5,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3674937296789962752,3,[2,0,5],true) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,0,3,5],true) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (4899991162510656512,4,[4,5,2],false) := mkSlice (w := 10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14699973487531969536,5,[5,2,0,4],false) := mkSlice (w := 10) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (864704322795998208,3,[5,4,0],false) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3233857728,3,[4,0,3],false) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(3674993371882992384,6,[5,0,4,2],false),(4629771061636907072,3,[4,5],false),(2459528347070365696,3,[2,3,5],true),(17361641481138401520,8,[1,0,3,5,4],false),(1085102592571150095,8,[5,4,1,0,3],false),(1085102592318504960,6,[0,1,4,3],false),(3674993371027341312,3,[0,4,2],false),(13511005043687472,3,[0,4,5],false),(14355442855575552,3,[0,4,2],false),(50529027,3,[4,0,3],false),(3458817291183992832,5,[0,5,4],false),(5764695485306654720,4,[1,4,5],false),(23925738092625920,3,[1,4,2],false),(202116108,3,[4,0,3],false),(13889313184910721216,6,[0,3,5,4],false),(3472328296227680304,6,[0,3,5,4],false),(1080880403243335680,5,[0,1,4],false),(19140590478557252,4,[4,5,2],false),(18374966859414961920,9,[5,1,2,0,4],false),(12297641735351828480,4,[3,2,5,1],true),(1080880403494997760,6,[5,4,1,0],false),(18374966855136706560,6,[0,1,2,4],false),(18446744069414584320,7,[0,1,3,2,4],false),(9259542123273814144,3,[4,3,5],true),(9838263505978427528,4,[4,3,2,5],true),(2314885530818453536,3,[4,3,5],true),(12297829382473034410,6,[4,2,3,1,5],true),(868082074056920076,5,[5,4,0,3],false),(18014673391583296,3,[4,5],false),(16557098929935,4,[5,0,1,3],false),(13835269164735971328,4,[5,0,4],false),(4611756388245323776,3,[4,5],false),(23925738098196565,5,[1,4,5,2],false),(17294086455919964160,6,[1,5,0,4],false),(3689348814741910323,7,[0,3,5,4,2],false),(67555025218437360,5,[0,1,4,5],false),(14757395258967641292,7,[5,2,0,3,4],false),(808464432,3,[4,0,3],false),(264913582878960,4,[5,0,1,3],false),(71777214294589695,6,[0,1,4,5,2],false),(3674937296789962752,3,[2,0,5],true),(3689292520605548544,4,[2,0,3,5],true),(4899991162510656512,4,[4,5,2],false),(14699973487531969536,5,[5,2,0,4],false),(864704322795998208,3,[5,4,0],false),(3233857728,3,[4,0,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs; unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(19,[]),(9,[]),(11,[]),(2,[]),(32,[]),(21,[]),(15,[]),(5,[]),(12,[]),(0,[]),(16,[]),(29,[]),(13,[]),(6,[]),(23,[]),(26,[]),(34,[]),(36,[]),(10,[]),(27,[]),(28,[]),(24,[]),(41,[]),(1,[]),(16,[(1,0,2)]),(8,[]),(37,[]),(14,[]),(16,[(2,0,2)]),(39,[]),(16,[(3,0,2)]),(21,[(1,0,3)]),(35,[]),(40,[]),(5,[(0,0,3),(1,0,2)]),(21,[(3,0,3)]),(26,[(0,1,4)]),(25,[]),(20,[]),(22,[(0,0,2),(1,0,4)]),(3,[]),(26,[(0,0,4)]),(4,[]),(27,[(0,2,3)]),(4,[(0,3,4),(1,1,3)]),(33,[]),(0,[(0,0,3),(2,2,4)]),(18,[(0,0,4),(1,3,4)]),(16,[(1,1,2)]),(16,[(1,0,1)]),(16,[(0,0,2)]),(38,[]),(18,[]),(0,[(0,0,2)]),(14,[(3,2,3)]),(5,[(0,0,3),(2,2,4)]),(16,[(2,0,1)]),(18,[(0,0,2),(1,3,4)]),(4,[(1,1,3)]),(3,[(0,1,2),(1,1,4)]),(22,[(3,0,4),(1,1,5)]),(3,[(0,3,4)]),(16,[(3,0,2),(2,1,3)]),(36,[(1,0,4)]),(43,[]),(22,[(1,1,4)]),(18,[(0,0,4),(1,3,5)]),(0,[(3,1,2)]),(16,[(2,0,2),(1,1,3)]),(4,[(3,1,3)]),(3,[(0,1,2),(0,3,4),(1,1,4)]),(4,[(1,1,3),(0,4,5)]),(4,[(3,1,3),(0,3,4)]),(4,[(0,3,4)]),(3,[(0,1,2),(0,3,4)]),(22,[(1,0,1)]),(3,[(1,1,4)]),(3,[(2,3,4)]),(4,[(2,1,3)]),(18,[(1,3,4)]),(3,[(0,1,2)]),(18,[(2,0,4),(1,3,5)]),(45,[]),(4,[(2,1,3),(2,4,5)]),(3,[(3,1,4)]),(30,[]),(18,[(0,0,1),(1,3,4)]),(16,[(3,1,2)]),(18,[(0,0,1),(3,3,4)]),(18,[(2,0,3),(0,4,5)]),(16,[(3,0,2),(1,1,3)]),(3,[(3,1,3)]),(4,[(0,1,3)]),(4,[(0,1,2)]),(4,[(2,2,3)]),(18,[(0,0,1),(3,3,4),(1,5,6)]),(18,[(2,0,1),(1,3,4)]),(18,[(2,0,1)]),(4,[(3,1,3),(2,2,5)]),(21,[(3,0,3),(1,1,4)]),(18,[(3,3,4)]),(18,[(0,2,4),(3,3,4)]),(4,[(3,1,2)]),(18,[(2,0,1),(1,4,5)]),(4,[(0,2,3)]),(18,[(0,0,4),(3,3,4)]),(20,[(1,1,3)]),(18,[(1,3,4),(0,0,5)]),(14,[(1,2,3)]),(18,[(0,0,2),(3,3,4)]),(18,[(2,0,4),(3,3,4)]),(16,[(0,0,2),(1,0,2)]),(4,[(2,1,3),(2,2,5)]),(18,[(1,3,4),(3,3,4)]),(4,[(0,3,4),(2,1,5)]),(18,[(0,2,4),(1,3,4)]),(4,[(0,3,4),(1,1,5)]),(18,[(0,2,4),(2,3,4)]),(18,[(2,0,2),(1,3,4)]),(18,[(2,0,3)]),(18,[(1,3,4),(0,0,2),(2,5,6)]),(18,[(0,0,2),(3,3,4),(2,0,6)]),(15,[(3,2,3)]),(18,[(3,3,4),(2,0,5)]),(18,[(2,0,4)]),(18,[(3,3,4),(1,1,5)]),(18,[(0,0,1),(2,3,4),(1,5,6)]),(3,[(0,3,4),(1,1,4)]),(3,[(3,3,4)]),(0,[(0,0,1)]),(22,[(3,1,4)]),(18,[(3,2,4),(1,3,4)]),(18,[(2,0,4),(1,3,4)]),(18,[(0,0,1),(2,3,4)]),(18,[(0,0,4),(2,3,4)]),(0,[(0,2,3),(2,0,4)]),(18,[(0,0,4)]),(18,[(0,2,4),(0,3,4)]),(5,[(0,0,1)]),(5,[(2,0,2),(2,1,4)]),(18,[(2,0,3),(1,4,5)]),(4,[(1,1,3),(0,3,4),(2,5,6)]),(18,[(0,0,1),(0,3,4)]),(18,[(2,0,1),(3,3,4)]),(18,[(0,3,4),(1,3,4)]),(18,[(3,3,4),(2,1,5)]),(5,[(2,0,1),(1,2,4)]),(18,[(2,0,1),(3,3,4),(1,5,6)]),(18,[(2,0,2),(3,3,4)]),(18,[(3,2,4),(3,3,4)]),(18,[(3,2,4),(2,0,3)]),(16,[(0,1,2)]),(18,[(1,3,4),(0,0,2),(2,4,6)]),(18,[(0,2,4),(2,3,4),(1,5,6)]),(5,[(2,1,2)]),(18,[(1,1,4),(0,0,5)]),(18,[(0,0,1),(1,3,4),(0,0,6)]),(4,[(2,1,3),(2,0,5)]),(18,[(1,1,3),(0,0,5)]),(18,[(0,0,3),(1,4,5)]),(18,[(1,1,3)]),(0,[(0,0,1),(0,0,3)]),(18,[(0,0,4),(2,3,5)]),(18,[(1,1,4)]),(5,[(0,0,2),(0,3,4)]),(18,[(3,1,3),(3,3,4)]),(18,[(2,0,1),(2,4,5)]),(3,[(2,3,4),(0,1,2)]),(18,[(0,0,2),(1,1,4)]),(18,[(1,3,4),(0,2,5)]),(18,[(2,3,4),(0,0,2),(2,4,6)]),(18,[(0,0,1)]),(18,[(0,0,2),(2,4,5)]),(3,[(2,3,4),(1,1,4)]),(36,[(0,0,1),(1,0,4)]),(18,[(3,2,4),(2,0,5)]),(18,[(1,1,3),(0,2,4)]),(18,[(0,0,4),(3,2,5)]),(5,[(1,0,1),(0,3,4)]),(4,[(3,1,2),(1,3,5)]),(18,[(0,2,4),(1,1,4)]),(18,[(3,2,4),(0,0,4)]),(18,[(1,1,3),(0,0,2)]),(3,[(1,3,4)]),(18,[(2,0,4),(1,2,5)]),(3,[(2,3,4),(0,1,2),(1,1,4)]),(18,[(0,0,4),(3,2,5),(1,3,4)]),(4,[(0,2,3),(1,1,5)]),(18,[(0,0,4),(3,2,4),(2,0,6)]),(18,[(3,1,4)]),(18,[(0,0,2),(2,3,4)]),(3,[(0,1,2),(2,3,4),(1,5,6)]),(18,[(3,1,3),(1,4,5)]),(18,[(0,0,4),(1,3,4),(3,2,4),(2,0,7)]),(18,[(3,1,3)]),(4,[(2,2,3),(2,4,5)]),(18,[(1,3,4),(3,2,4),(2,0,6)]),(18,[(3,2,4),(2,0,4)]),(18,[(0,0,2)]),(18,[(0,2,4)]),(18,[(3,2,4),(0,0,4),(1,3,4)]),(4,[(2,1,3),(0,3,4)]),(5,[(0,1,2)]),(16,[(2,0,1),(1,2,3)]),(4,[(0,1,2),(1,3,5)]),(18,[(3,1,3),(2,4,5)]),(18,[(0,0,4),(2,0,4)]),(18,[(3,2,4),(2,0,5),(1,3,6)]),(18,[(3,1,4),(2,0,5)]),(18,[(3,1,3),(2,0,5)]),(18,[(1,3,4),(3,2,5)]),(4,[(0,3,4),(3,1,5)]),(18,[(2,3,4)]),(4,[(0,3,4),(0,2,5)]),(3,[(3,1,3),(1,4,5)]),(4,[(0,3,4),(0,1,2)]),(3,[(2,3,4),(3,1,4)]),(3,[(3,3,4),(0,1,2)]),(18,[(0,2,4),(3,1,3)]),(4,[(0,3,4),(0,1,5)]),(18,[(1,1,3),(0,4,5)]),(4,[(0,3,4),(3,1,2)]),(18,[(0,0,2),(2,4,5),(1,3,6)]),(18,[(0,0,2),(3,1,3)]),(16,[(2,1,2)]),(4,[(0,1,2),(2,0,5)]),(21,[(3,1,3)]),(15,[(0,0,1),(2,0,3)]),(18,[(3,1,3),(0,0,4),(3,3,4)]),(18,[(0,3,4),(2,0,5)]),(18,[(3,3,4),(3,2,4),(2,0,6)]),(5,[(2,0,1),(2,2,4)]),(4,[(3,1,3),(1,2,5)]),(18,[(0,0,2),(2,4,5),(2,3,6)]),(18,[(0,0,2),(0,3,4)]),(3,[(0,1,2),(1,3,5)]),(4,[(0,3,4),(2,1,5),(2,0,6)]),(18,[(0,0,2),(3,1,4)]),(18,[(0,2,4),(3,1,4)]),(18,[(0,0,2),(3,3,4),(1,1,6)]),(18,[(0,0,2),(1,1,3),(0,0,6)]),(5,[(0,0,1),(0,3,4)]),(4,[(0,3,4),(0,2,3)]),(18,[(3,2,4)]),(18,[(2,0,2)]),(4,[(0,3,4),(3,1,3),(2,2,6)]),(4,[(0,3,4),(1,1,5),(3,1,3)]),(18,[(2,3,4),(3,3,4)]),(18,[(2,0,3),(2,4,5)]),(18,[(0,0,3)]),(18,[(0,3,4)]),(15,[(2,0,3)]),(3,[(1,1,3)]),(4,[(0,3,4),(2,1,3),(2,0,6)]),(5,[(0,0,3),(2,1,4)]),(10,[(3,0,2)]),(18,[(1,1,3),(0,0,4)]),(18,[(1,0,3),(3,3,4)]),(18,[(3,1,3),(0,0,2),(3,3,4)]),(4,[(3,1,2),(2,3,5)]),(18,[(0,0,4),(1,1,4)]),(18,[(0,2,4),(3,1,3),(1,4,6)]),(18,[(0,0,2),(2,3,4),(1,1,6)]),(31,[]),(4,[(2,2,3),(1,1,5)]),(18,[(3,3,4),(2,3,4),(1,5,6)]),(18,[(3,3,4),(0,0,3),(1,5,6)]),(18,[(0,2,4),(2,3,4),(1,1,6)]),(22,[(1,1,4),(3,3,5)]),(0,[(0,2,3),(3,1,2)]),(4,[(0,1,2),(1,1,3)]),(4,[(0,3,4),(0,1,3)]),(5,[(3,0,1)]),(4,[(0,1,2),(2,3,5)]),(18,[(0,0,2),(1,1,4),(3,5,6)]),(18,[(2,0,1),(3,2,4),(2,0,6)]),(4,[(0,3,4),(3,1,3),(1,2,6)]),(18,[(3,2,4),(2,0,1)]),(4,[(0,3,4),(2,1,5),(3,1,3)]),(18,[(2,0,3),(1,3,4)]),(4,[(0,3,4),(0,1,2),(1,3,6)]),(4,[(0,3,4),(1,1,3),(0,1,5),(2,6,7)]),(18,[(1,1,3),(0,2,4),(3,3,4)]),(4,[(0,3,4),(2,1,5),(2,2,6)]),(7,[]),(4,[(1,1,3),(0,3,4),(0,1,6)]),(18,[(0,2,4),(3,3,4),(1,1,6)]),(18,[(0,0,4),(1,1,5)]),(18,[(1,3,4),(3,2,5),(2,0,6)]),(42,[]),(15,[(0,0,3)]),(4,[(0,3,4),(0,1,2),(1,1,3)]),(18,[(1,1,3),(0,0,2),(2,4,6)]),(18,[(3,3,4),(0,0,4),(1,3,6)]),(4,[(3,1,2),(0,3,4),(1,1,3)]),(4,[(3,1,2),(1,1,3)]),(4,[(1,1,3),(0,1,2),(2,0,6)]),(4,[(3,1,2),(2,1,3)]),(18,[(2,3,4),(2,0,5)]),(18,[(1,1,3),(3,4,5)]),(4,[(3,1,3),(0,3,4),(1,1,3)]),(18,[(0,0,4),(3,3,5)]),(18,[(0,0,3),(2,4,5)]),(18,[(1,1,4),(0,0,2),(2,4,6)]),(18,[(0,0,2),(2,4,5),(1,1,6)]),(16,[(0,0,1),(1,0,1)]),(22,[(3,1,4),(1,0,5)]),(18,[(0,0,4),(3,1,5),(1,3,6)]),(5,[(3,0,1),(1,2,4)]),(18,[(2,0,3),(3,4,5)]),(18,[(0,0,2),(1,1,3),(0,4,6)]),(4,[(0,3,4),(0,1,2),(2,0,6)]),(18,[(0,0,4),(3,1,3)]),(18,[(0,0,4),(0,3,5)]),(4,[(0,3,4),(1,1,3),(0,1,2),(2,0,7)]),(18,[(0,0,4),(0,3,4)]),(3,[(1,1,4),(0,1,2),(1,3,6)]),(4,[(0,3,4),(2,1,3),(2,2,6)]),(4,[(0,3,4),(1,1,3),(3,1,5)]),(18,[(2,0,4),(1,1,3),(3,3,4)]),(18,[(0,0,4),(3,3,5),(1,1,6)]),(18,[(3,2,4),(3,3,4),(2,0,6)]),(18,[(0,0,4),(2,3,5),(1,1,6)]),(18,[(0,0,2),(3,1,3),(1,4,6)]),(18,[(3,2,4),(1,3,4),(0,0,6)]),(3,[(1,1,4),(3,3,5)]),(4,[(0,3,4),(2,2,5)]),(3,[(0,3,4),(1,1,5)]),(4,[(0,3,4),(3,1,5),(2,2,6)]),(4,[(0,3,4),(0,1,2),(2,3,6)]),(18,[(3,3,4),(2,0,5),(3,1,6)]),(5,[(3,0,1),(2,3,4)]),(18,[(3,2,4),(0,0,4),(1,3,6)]),(18,[(0,0,4),(3,1,4)]),(3,[(0,1,2),(1,3,4)]),(3,[(0,1,2),(0,3,4),(1,5,6)]),(18,[(0,0,4),(3,1,5)]),(18,[(3,2,4),(2,0,5),(3,3,4),(2,0,7)]),(5,[(0,1,3),(2,1,2)]),(4,[(2,2,3),(0,3,4)]),(18,[(0,0,4),(3,1,5),(2,3,6)]),(18,[(0,2,4),(3,1,3),(2,4,6)]),(18,[(0,0,2),(3,3,4),(2,0,6),(0,1,7)]),(18,[(1,3,4),(0,0,5),(3,2,6)]),(4,[(3,1,3),(1,1,3)]),(18,[(3,3,4),(0,0,2),(2,4,6)]),(18,[(2,3,4),(0,0,4),(3,3,4)]),(18,[(2,0,4),(0,3,4)]),(18,[(0,3,4),(0,0,2),(1,3,4)]),(18,[(0,0,4),(1,1,3),(0,5,6)]),(18,[(2,3,4),(0,0,2),(3,3,4)]),(18,[(3,3,4),(0,0,3)]),(18,[(0,0,4),(3,3,4),(1,1,6)]),(18,[(0,0,2),(2,4,5),(3,3,6)]),(4,[(1,1,3),(3,1,3),(2,2,6)]),(18,[(0,0,4),(0,3,5),(1,3,5)]),(18,[(3,3,4),(2,1,5),(0,0,3),(1,5,7)]),(18,[(0,0,4),(2,3,5),(3,3,5)]),(18,[(0,0,4),(3,3,4),(3,2,4),(2,0,7)]),(18,[(2,0,4),(1,1,3)]),(18,[(3,3,4),(2,0,3)]),(18,[(0,0,4),(2,3,4),(1,1,6)]),(0,[(0,0,2),(2,1,4)]),(18,[(0,0,2),(2,4,5),(0,3,6)]),(18,[(2,0,4),(1,3,5),(3,1,6)]),(18,[(3,3,4),(2,3,4),(1,1,6)]),(4,[(0,3,4),(1,1,3),(3,1,3),(2,2,7)]),(18,[(0,0,4),(2,3,5),(3,3,4)]),(18,[(3,2,4),(0,0,4),(3,3,4)]),(4,[(0,3,4),(0,1,3),(1,1,3)]),(4,[(0,3,4),(1,1,3),(3,1,5),(2,2,7)]),(18,[(2,0,4),(2,3,5)]),(18,[(0,0,4),(3,3,4),(2,3,5),(1,1,7)]),(18,[(0,0,4),(1,1,3),(3,5,6)]),(18,[(3,3,4),(2,3,4),(2,0,6)]),(18,[(3,2,4),(2,0,5),(1,3,4),(0,0,7)]),(18,[(3,1,3),(0,0,2),(2,4,6)]),(18,[(0,3,4),(0,0,2),(2,4,6)]),(15,[(0,0,1),(1,2,4)]),(18,[(3,2,4),(2,0,5),(3,3,6)]),(18,[(0,0,2),(2,4,5),(1,1,3),(3,4,7)]),(18,[(0,0,4),(3,2,5),(1,3,5)]),(4,[(2,1,3),(3,1,3),(2,2,6)]),(18,[(0,0,4),(3,2,5),(3,3,4)]),(5,[(2,1,2),(1,0,4)]),(18,[(0,0,2),(1,1,3),(3,4,6)]),(18,[(0,2,4),(3,3,4),(2,1,6)]),(4,[(0,1,3),(1,1,3),(3,5,6)]),(18,[(0,0,2),(3,3,4),(2,3,4),(1,1,7)]),(18,[(0,0,4),(3,3,4),(2,3,4),(1,1,7)]),(18,[(0,0,2),(1,3,4),(3,3,4)]),(4,[(0,1,3),(1,1,3)]),(4,[(3,1,3),(2,1,3)]),(18,[(0,0,2),(2,4,5),(1,1,3),(0,0,7)]),(18,[(3,3,4),(2,0,5),(0,1,6)]),(18,[(0,0,2),(2,3,4),(1,5,6)]),(18,[(0,0,4),(3,3,4),(2,0,6)]),(18,[(2,3,4),(1,1,5)]),(18,[(0,0,2),(3,3,4),(2,0,6),(3,1,7)]),(18,[(0,3,4),(1,3,4),(0,0,6)]),(18,[(3,1,4),(0,0,2),(2,4,6)]),(18,[(0,0,2),(2,4,5),(3,1,6)]),(18,[(0,0,2),(0,3,4),(1,3,4),(3,6,7)]),(18,[(0,0,4),(1,3,4),(3,3,4)]),(33,[(0,1,3)]),(18,[(0,0,2),(3,1,3),(2,4,6)]),(16,[(2,0,2),(2,1,3)]),(18,[(3,2,4),(2,0,3),(0,4,6)]),(18,[(2,0,1),(1,4,5),(3,3,6)]),(3,[(1,3,4),(0,1,2),(1,3,6)]),(18,[(0,0,2),(2,4,5),(3,3,6),(1,1,7)]),(18,[(2,0,4),(1,2,5),(3,3,4)]),(3,[(2,2,3),(1,3,4)]),(16,[(2,1,2),(1,0,3)]),(18,[(0,0,2),(3,3,4),(1,1,3),(0,0,7)]),(18,[(0,0,2),(2,4,5),(3,3,4),(2,0,7)]),(18,[(0,0,2),(2,4,5),(3,3,4),(1,1,7)]),(18,[(2,0,4),(3,1,3),(3,3,4)]),(18,[(0,0,2),(2,4,5),(2,3,6),(1,1,7)]),(18,[(1,1,3),(3,3,4)]),(18,[(0,0,2),(2,4,5),(2,3,4),(1,1,7)]),(18,[(2,0,4),(0,0,4),(3,3,4)]),(18,[(3,3,4),(3,1,3),(2,0,6)]),(18,[(2,0,4),(3,2,4),(3,3,4)]),(18,[(0,0,2),(2,4,5),(1,1,3),(0,4,7)]),(18,[(1,1,3),(0,0,4),(3,3,4)]),(3,[(2,3,4),(0,1,2),(1,3,6)]),(18,[(2,1,4),(2,0,3)]),(18,[(2,0,4),(0,0,4),(3,2,6)]),(18,[(3,3,4),(1,1,3),(0,0,6)]),(18,[(0,0,3),(2,4,5),(2,1,6)]),(3,[(2,3,4),(1,1,4),(0,1,2),(1,3,7)]),(3,[(2,3,4),(1,1,4),(3,3,6)]),(18,[(0,0,4),(3,3,4),(1,1,3),(0,0,7)]),(18,[(1,1,3),(0,0,2),(3,3,4)]),(5,[(3,0,1),(0,1,3)]),(18,[(0,0,4),(3,2,5),(3,3,5)]),(18,[(0,0,4),(1,1,3),(0,0,6)]),(5,[(0,1,2),(1,1,2)]),(18,[(3,1,3),(0,2,4),(3,3,4)]),(18,[(0,0,4),(3,1,3),(2,4,6)]),(44,[]),(18,[(2,0,3),(0,3,4)]),(18,[(0,0,4),(3,1,3),(1,4,6)]),(18,[(0,0,4),(1,3,4),(3,2,6)]),(18,[(3,3,4),(2,1,5),(0,0,3)]),(18,[(3,2,4),(2,0,3),(3,3,4)]),(16,[(2,0,1),(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,16,17,18,19,20,21,22,23,24,26,28,30,33,34,35,37,38,39,41,42,43,45,46,47,48,49,50,51,56,57,58],[0,2,4,6,8,9,10,11,12,13,14,15,25,27,29,31,32,36,40,44,52,53,54,55,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,4,16,64,256,512,1024,2048,4096,8192,16384,32768,33554432,134217728,536870912,2147483648,4294967296,68719476736,1099511627776,17592186044416,4503599627370496,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 449 449 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P_3 : List (List Nat) := []
def stop_d_3 := dS 75 [0x48aad0d1846c3d9fd08439869e0844838e5d1844868d187410e98174483822e74483802d18402d582a044802d318402d28508402d2818145902d58044806d5f844806d1874]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P_3 449 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 15 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[24,452,453,463,285,460,456,455,454,451,449,459,457,315,14,4],[461,450]]
def stop_d_4_0 := dS 576 [0x48386987538698087548380c18753822e1705483802d5053802d508053802d181053802d5810538bde02d1050c582a70502d512a054838cc1875cc3b58705480c318754802d350502d35080502d31810502d358105bde02d310502d74d5105996281f856289808750c28508750c281817502d285105590c587055902d5105c863dc75cc895870548a6d293f8548293f3df852953e50805293c3d080542d293080548e8293f854829318f852935cd105293981f852939808752935c080529327d105c82931f85c82930875f4d2930805293fed1054838295f85483829187506d51f8054806d570506d50870506d18170506d58170502d06d5105462f06d17052928f3d1f852928508f852928181f85296fd51f8574d5087e9d574d1817e9d54829d4d5f852914e51f8566fd51f85996d4d105644db9705489938625489964935996492815c8639b75c86ea705996ca10557e63b90571d36db850571d6c2d505886c2d5805886861c35a0d61c318588682c605c837d6215a0d2c65805c86257d15c8637cd75c86f6d705c8a0d6305a0d62858056f72f5105a0df2e65805c8b8d6375664df9580571d664d505ded6587056397e705d1e23181520d68da2456888d241588d621815]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 15) (nx := stop_x_3) (dH stop_P_4 449 35 [0x62ad62d1707d081b0f82d1921dd9d5a7a0a7ad0ad0010ef]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 575 [0xaa21817a5aab0d18105aab0d5810578d8d3980854851d387818548aa3878185aa78582a0548fa29845fa2984085aafa5810548aa7831852cb9840852b4ecb50852b4ecb1815aa78285085aa78281815239cb5085239cb181559aa7858052c3d9fd4085398d7d0875483813d1875480cd1847548993825a5487ad99382548993821954899382395483823d1875488c39187548992393599239281548fa18475483809187569633db9156ede4e31056948686356a2d3980854868d21815210e9814210e98c4d1538d929815210e981054838222e15686ace10571d686280569cdf9580571d69cd505680c228150c21817a571d68630571d0c51058868d510588486838656869c10569c981058868da63542d6ea10542d6ca10548e5ded2f505e5dec3ac05e5d63ac053de6c3d08056c3d4de0805651eb9705e53f42d3080572d42d630542d615d30581e63b905620eb9705e5d350805bb480b6354863c3d0854842d6308548e8e5d30548e5d31805e5d318105489963f853f0d1ee1056398101d5bb639875bb6398085bb6398154ad398087539869e105398c4d087565cc6e10565c9fd105bbc863754838e5d5054868d570568d517054838ec18754838d9187548993867548386f0d753898c4d175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 15) (nx := stop_x_3) (dH stop_P_4 458 33 [0x6a01af54a6782191cef1a401caf0e42a4a023f3ad3a5a56ad051addd]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 := dS 96 [0x2987bd7e2f45488be21815d1e382181548682392a548d0d23918548aa2182a548aad0d505aad0d50805aad0d18105aad0d58105aad0d1ad105488ce382456823971e1568aa2281529d23917a56823917a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 15) (nx := stop_x_3) (dH stop_P_4 463 4 [0x13f1ed002f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 208 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[15,4,24,3,14,35,0,2,9,21,29,1,71,69,22,26],[112,11,47,36,19,45,8,204,63,544,162,25,38,522,521,10],[605,593,6,519,633,523,531,535,542,7,543,549,608,13,282,570],[475,480,285,12,609,612,40,315,588,625,626,489,592,524,357,564],[476,55,600,449,558,562,559,652,488,561,569,498,553,450,548,547],[546,643,49,653,367,454,57,636,635,634,533,532,632,631,630,460],[629,520,622,571,371,568,619,517,585,506,68,651,270,499,510,615],[509,560,516,107,504,613,610,502,31,100,590,477,86,44,478,479],[604,472,28,485,596,484,474,607,501,503,611,306,473,505,507,471],[584,373,470,469,490,616,514,467,617,468,618,583,465,591,567,566],[552,620,297,587,390,463,518,623,624,461,527,528,529,595,530,457],[459,264,486,586,389,565,534,577,537,637,538,539,638,639,540,575],[556,359,456,462,640,574,641,573,647,646,452,648,649,650,451,572],[545,515,614,91]]
def stop_d_5_0 := dS 671 [0xb8d6358706d1d6f95810671dd1d6510659d1d65870648635dd506635dd50806635dd18106635dd58106c86231fd16c862364d0696e6231816622864d580662f52f5106664df95106596264d58066364d58706792f623106c86231dd066862378d16ded62581066378d508766378d18176b52f6351066300e5870614d652d510668952d58706ded651706813f62310662397e106623672f1066398e170680e635080680e631810680e3510bc6c88fd623160f2f6231065fe623106f03f62310668ab2391066838285d106994a63106c1d6ad231816d1e23510659c8270d406c862370d066ad6231816c8ab270d406c1d8dd231068dd22841068dd623106c862381d06682f63f41064cd6828b41620d4cd682406c1d23acd106682288b41620d68228406228acd410668228c6d4066822865d106eb28b18416682898b41620d68289406da261e541668da22b41620dda2184166835d24106c835d2410699e35d218416a988d2541688d21841588d35d218416686238b1620d6862306623acd10668623c6d0662288b181662898b1816da622b1816da628b51635d621810688d625106689b2f2410668b9d24106c8b9d24106688a28b41620d688a2406688cd24106c88cd2410668ecd231064dd62d2540662d28b1841620d62d218406eae2184106e0e3824106e0e623106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 449 61 [0xd21a88feaa1c7f5b32fe32fe1bfe32fe88fedd5b31bfe1b2f19ff1bfe32fed30fe1c5fd67a7fb90fed3c07fe3c07fe07fe3c13fe94fe94fe13fed13fe77d770b0b09fe3e7809fe8aa0ed8a3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 670 [0x2c61c2181637d61c25162c25150d0662843f5106686260d106c86260d1066257d181066257d58106657d517ed0661c260d181661c257d516d9260d510662962f51066260d50858d66260d18158d66257d5158d6b8635c106dcd6517066c2d5170661c35087661c3181762c65087062c6181706c7d2c517062c5170bc637d65170648660d5706660d508706660d181706660d581706657d5170663f4e170625dc863706b823f4e106c862317cd663587cd7066862f6d106c862f6d1066f6d5087066f6d1817066f6d587056862f7d106c862f7d1066f7d5087066f7d181706623c63f0806313f62308066963b91a064856d6230656d623080656d6a2d3106b5e56d2310694e62395e1662395e111d644e623111d662398111d662398081a66c2f6231066239ee106c8623111d6c8623081a6483862181a656d386210646e6228111d66228e5e111d6e86228111d6622818111d656d62281068856d631a068844e631a068856d631068868631a0688c8631a0656db823106dcd2511a0688b83181a06b8a0d351a06873f63510610dd935706c810d6370610d628587062910d35870648a0d63506a0d6350806a0d6318106a0d635805a0d6358106a0d6285106a0df2e65106a0d6330d106a0d6358706a0d3510bc656d10d2310605e2318106c8b8d62316b8d6350876]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 458 67 [0x1d0fd1004fe126bfe027f89fe36bfed189fe2afe2afed2afe0e21121a316afe7afe39fe0e32a35cc7a8b39feba39fe66a75fe6ffe25fe30e4cd4c225fe1e4c221caf2ddd3311a75fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 671 [0x6ca181706c86d837063a631810688c86b631648e86b63766b635c106c86b6317648386b6576296b351f86db296b3106c86cd623166cd6358706c7d74d5170629350dd7066483f5105f8e6334d706db6334d70663072f1706a86334d7066382e1706293534d70674d5170bc66891d6228164891d63187691d6285087691d62818176a2ea82f6510662c52f5106b8ec23ac0669b863b90657e635080669b83550d06b862398086c8b86230864838b862186dcd625810671db862850636db8f951064bb894d51064862c2d50662c2d50806e862c2d10662c2d18106a862c2d10662c2d581069a2f6c2d51066c2d51a8d064b6c2d51066c2df9510671db86350688b86c2d506b8a0d631806b8a0d628506b8a0df2e65068868b8630688c8b8630688b86285806886c2d5106b869c5106b8a0d635806b82382e10662df2f51066861c231661c2398163861c2181661c22818168861c31816b3e61c2181641e61c218161cd9231816b3ed92510688b861c3186a0d61c3506c890d6231656e635106f8d25150d0690da0d63506b856e6350665d2f2351688b8f8d650688b83550d06682c62106c82c62106882c618106882c510bc637d62581068837d6510688b82c61806b8a0d2c650688b82c65806a0d2c6510648b837d625688b837d650688b841e650688b8b6e2c606b82c62273f06]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 465 67 [0xd7afe9a3efe9a04fe4a88110a7a3e9a1a52fed332a5cc5a047fe55fed5b1158fe55fed5ffe659fe5dfe6ffe58fe25fed76fe176fe62fe2359fe0d445ffed5dfeea1d2f0dd0262fed11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 667 [0x2931808706682931706a82931f806a8293087062939817062935c105293581f8062935808706c82931706f4d293105382951f806483829570638295087063829181706382958170606d517052906d51706292851f85292851f80629285087062928181706296fd51706b5d29350806b5d2931810629aad351f8629aad35087629aad31817629351f8e9d62935087e9d62931817e9d62974d51f8062974d5087062974d18170629fce517067ce74d5170674d5170e9d629d4d51f8064829d4d570629d4d50870629d4d18170629d4d5817062914e517064829635f8699296310648db296306db296308062963f0d10629635c10606d6517062962851f8666fd517066aad3508766aad31817674d650870674d6181706fce6517062974d630d106486d4d57066d4d5087066d4d1817066d4d581706614e51706296d4d30d106623c3d080642d62308066963b9706644d508706675d508706683d3b97060fd635080648996230699623080668e9923106623981f8662398087662327d106c86231f86c8623087648386218769938621066228f3d1f866228181f869962281064864931876996493106649285087664928181768899631068868637066380d170688c86370663589b7066ea5087066ea1817066ea587056ca508706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 475 159 [0xd1154fe3afe2ffe53fedd3afe01d0d01001014ffe313dfe4efedd31d21223112d333fe11f1fd11fe1f0f1effd1eef21edf0ddd660d0e0d0d0d101fe2bd2e11e7f101fe2b0efeddd30fe0e178fe49fe1104fe78fe49fe14a04fedd4a4bfe1e3fd2d1e1f3101e2f99fed100f99fe126d23ffe7cd157fe45fe44feba387fe3efe45fe9ad41fe44fe9ad41fe9ad9a4cfeba0a06fe6cd11afe1afed1afe0e21021a316afe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 664 [0x38d9517060b386087064838650876483861875483861817699386170668386170648db386706db38608706386f0d170648a8386706a838608706386981753869817063865c1053863b58706386582a70648380c5706380c508706380c181706380c5817063802d51050c512a7064838cc570638cc50870638cc18170638cc581706cc3b51706483863187663b358706480c357060c35087060c31817060c358170602d3510548cc35706cc3508706cc3181706cc3581706628f3d1f876628508f8760b62808706628181f876996281706686281706db62808706628f0d1706a8628087066289817066285c105f4d62810514d6285080614d62818106628508a8d06628181a8d0636d651a8d0614d694d5106386285087638628181760c2851706cc285170614d635080614d631810614d386510699b5d63106640e31810663d6d170659c8637065938658706590c517066358dc7063ad631706c868937063868958706cc8951706da6350876da6318176da6358706f0e35170645d2935f806a6d2931f806293f3d1f806482935f85482935f8062935101d06293508f806bb293508060b29308706293b908706bb2935106e82931f80648e8293706e82930870629343d1706293181f8064829318706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 509 176 [0xd0c0a515fe511fe9a55eb20fe5fadd50d00a16fedfa0c22fa5022d00dd12e0221fe2dbeb84fe81fe3bd80fed4b27efedbdd0d0d0d27fe667cfe61ecfdd20fed221fed6cb2cb74fe3b72fed4b71fe13df39b70fedd3d3d627fe6cfe63dd6238fe03fe5afe801febb0a03fe0efed0abbd2e02130fe3b4bdd4ad2dfe9bddd138fed60edc13102af97fe2b025f5cfe05afedd14bfe1e1a34fe36fe33fe11a01fed2ffed3dfed634fe2bd336fe0efed11fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 664 [0x48e5d63506ec63ac70648e4dd9570648e4d65706ecd935706e5d35105e4dd95170658e63101d06651e508706653e508706bb0b63706bb0b63080663c3d080563c3d08706bb63b970642d63080542d63087066b9e35080662e3508706dbe350870672d63b9706615d3b970681e6350806f8d6508706632e5087060ad63b9706620e5087066e7e5087062cd63b9706ec3508706d93508706bb48635086480b630876bb0b6310663c3d081064863b9087642d630810648e863f87648e8ec370648e8d93706e8d93170648e8630876486318f87648ec31870648d9318706ec3181706d93181706486318087699631f80648996370699630870668e9931706486863706686308706635cd1706db63101d06bbdb630806bbdb631064863f0d70663f0d08706872f3f0d17063f0d983f1706a863101d06bba863706bba8630806bba863106f1d639817663981f876a963981766398087563980870663980817603e6317064863987064ad3981706398c4d1706635c081066327d5c10677e65c10565c87e105635c1f806635c087066327d1706ec358705bb6358706c8631f876c8630875c86308176f4d6308106f4d631f806f4d630870663fed1706483865f87648386a1d7064838ec57064838d95706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 551 170 [0x244fd129fe37bfe1161167dfe1201f0ffe5c37fe50a10fe0a0add200f12fed52bfe5585fe8bfed51fffdddc8dfed7a95fed157fe52fe6a1d5c5c10fe5d0cfebad2bfe2ad34fe5d6a8505fe36fe1cd6a14fe6ad2a05fe03fed15feba2a1fcf1a51aba16fed0bfe0a0ffe1a37fe51a0cfeba2a02a54fed2a0dd2ffe87fe0afe86fe0cbbdfa2ad6a2dd96fe1030ad1e0d0020153fe3afe6a6a0e21121a312fe154ffed0a3dfe3efe550a14efeba1f4f533fefa1cd6a14fed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 := dS 659 [0xda621816a6e2e6251062f0e35810668d5d63106c8d5d631066863e2d106c863e2d106386e2d58106d9492318164868649236686492281664928f91816620bd51067862398086c87862308648387862186fa625810662cb5080662cb1810668627931662793981638627918166279281816f2d62791816e3d62791816689a62106c89a62106e1d625810668627b106c8627b1066254d1810688e4dd9510665ce5105d8e6308106635cd081060b63101d0688e8d9310688d9318106884868630688686308068842d63106a988639816886398081688398c4d10688c8630816886327d1068838d951068848386181688683861068868628106886289810669c508106e869c10569c18105a869c10569c5810569c5c2f51066289c1810669c94d5106639c1810688596863068863d6d106886868930688da63181688f0e3510688c86319b688b2e63106635c19b0669c05d10563d3d101d0688308d8ee10669cd3d1056ea5101d0688686ea10688c86ea1066ea5c1056ca5101d0688686ca1066ca80d10588c86ca1066ca5c1058867931816889a61810688e1d65106c862319b66862ea106c862ea1066862ca106c862ca10666be510545d63f3d70648a6d63f8764863f3df87648e5d350548e5dec3506ec3ac705]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 581 120 [0x30c2f0c2f1b1b020f020f5a0881a1a0bfe0aec5556fe61fe20cfe2a0bfe2550adec2ccd2569fe5279fe21e3a23a3ad3a883a3ad2123a3a10e3a6127f2efe124fd06fe0188110a8811d6c21001d883a3a010006fe6c881a1a97fe505fe5cfe64fe65fe66fe11d29fe0e1a245f6a6a1a2e6a1ad]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 := dS 664 [0x631be0810649e630810669c8630816c863081e96c8623150d668d2510568dd9251064868d2510638d92a1d1064838ec218164838d92181648683862166838d2d610668386a2d106a838d92106683862981638298c4d154838629816386298081638298c4d10638677d58106383be2510648380c2181668380c210638222e1050c25812a0648382cc181668382cc1062cc3b581063be235106480c231816680c23106682cc3106c72fd925106639d510562839d5106639d50810668d2d628106686a2d2810662289808164ad2289810622898c4d1066cbd28508066cbd281810629d6228106684b6281064b65087a064b61817a064bced6510662850804d0662818104d066285804d0511e628510668628f91066288bf9181671d62818106eb6f950806eb6f91810636dced2510636d6f95810671d36d6510662289cd580669cdf951064b694d5810668386228160c228508160c2281815eb2cc510638621817a60c2517a06684b631066350804d066318104d06635804d0511e6351066863f910671d631810671d38651060cf95105ba6f9181066831d63106c831d6310668693d3106c8693d3106693d2818106590c2581065931d618106c86231dc631d651dc066321e17ed06c8623140d63ad62281062cc895810609d621810668da62316da625140d6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 590 171 [0x55448cea24df226f1e425bf227fea8c08fe8c1c214fed08feec7a208c08fe200e296fe1e2dd0e2fa2d0c20d4eb256f4047b0d8821df4224840db20fe04021fecb1abf347b33a3a03a4a603adbb0e21dada11dada1dada1dada1164afe8d8873feaa47fe252f5b5b73fedd5b7b43fe63bd43fe402fe84b440e43fe884602fe4ad4a1eda0e21121a1a63fed40fe51fe51fe051fed4a664a689b02dfe338fe2efe6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 := dS 671 [0xbbe5417063a1ed2184063ae6e25406683a23406c83a234066838b3d2416681bd23106d9232e5106d9257d510637dd925106e4dd92ac106e4dd92a1d10612d623eed1612d0b623166230ce081672d67d651066ae625106dfd63b91066301eb91069ad62b91066912d6351669d93510669635bd106694863b91669644db910669675db910669633d50816699ad651066244db910635e6308e906635bd105635bd081066ed631e9066ed6308106e4e3b91e90698d635106f8d62b910669f8d651066220eb9106623392f106292f635106192f235106e8e4dd92106e8b1ed92106e4dd9218106b1ed921810669486318164868ec23064868d9230668ec2310668d9231066968630806686308e906486862308669686310668631e906681ae63106686cce310668ede6310668688e31064868d2d630668d2d63080668ffdd2d610668d2d6bfd10668ffd621066862bfd106686209e1066862c5e10648686a2d306686a2d30806c82f68a2d3106d2d6a2d310668f13f621066862b82f106b5ed2d631066862982f1066862882f106d2d6d5e3106a8e4dd9210689e630810663bae0810669639808166398081e9663981e90668623980866a2d398106d92398106a94ad2398164ad239808164ad6823106a92398c4d162398c4d08166823c4d106dee298c4d1062a03f98c4d106e4dd9258106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 604 52 [0x40a2b06b37c2b4dfe0d17c02b0025efd095fe46b36b56bd3ba0a46fe32a2a3046fed008fe230afe319af2386fe30e2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 := dS 670 [0x48382185a76483861d1847648384c18476483821819164838218197648993824548993824167ad9938210648993824769938219106683821910648382f0d47648382984763829840876483823918769938239106239581efd06239582a70648385b184765b5842a70648388c18476483823d57063823d5087063823d1817063823d5817068c3b584706488c3957068c395087068c391817068c3958170648993823464823931876992393106485b318476228f3d191f8622818191f867ad992281069922841f8699228191066822841f866822819106228f0d1910622898408762289819106d53f22841069938228416239285087623928181765b285408765b281841765923958706595b584706c8234dc769997d3410699da23416489949234699492284164838781847648fa54706fa5408706fa1841706fa584170648e809370648093187060939817060935c105c80931706483809570638095087063809181706380958170609285087060928181706c82349b76992ea4106c82ea4706992ca4106486838d82463a3984106c83a34106383a184106383a5841063abbe54106e83a2841063a28184106e83a1ed41063a1ed1841063ae6e541063a8ae1841063a3aed41063a343d47063a31819106993a341063a3f0d41063bd3a34106383a30d4106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 608 96 [0x5efe1c1cdd035fecc1b45fe98fe1b1b5bfed1bcacad1b35fe15fed01b16fe9cafaca0c98feeb4bcd3cfe9aa9dbeb9db3bfebc3bfed29bcd950fe50fecbd3cfecb03fecabb03cfe3bd742fe44b3b4b9b9b2dfe44fe41fe2c0ed92c9c001009c2cd906fe6c4cfe9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 := dS 671 [0x880cd54106884868382464838280d4164849d2184166849d241066829c410629c984106b0d380d41068868da2346da2380d41688fa18410688fa584106e8789c4106789c18410688c8093106099c510588e1d0951063afa541063ae1d541063a380d41068868279346279380d41688689a24069a280d4106c8782349b6682379d1063a308d41066812e24106c8782ea40642d2ea41063aea18410668233d410642d2ca410678ca80d41063aca184106235a2f41f863de2c3d408062c3d4de40806251eb94706023f42d23080672d42d2340642d215d340681e23b9406244db947060fd23b9406bb480b23464823c3d40864842d23408623c3d19080642d2319080648e813d37064813d3187064899235a0699235a10648992340869922a2f41069921a2f4106487ad9923067ad9923080699333f23106992340a2f069923e92f1064899234f8648992319069923190806682389d10648682319066823190806235cd19106f1d24e23f0d1624e992310623984101d6bb2398476bb23984086bb2398416a9239819162398190816f1d239819162398191f86239819087603e2319106b4d239808762398a92f106c9d398408763987bd470639863d40876398d7d170625cc6e410625c9fd41062327d19106bbc823476c823190816c823191f86c823190876483813d5706480cd54706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 620 63 [0x4aec1b9969fe779fe2efe68fe01e811fb56fe761fe8243fd242f7dfe585fe68fe8bfe8dfe7c5c10fe2bfe2a52cfe5efe5bfe05fe35fe0a0bfe0ffe37fe0cfe0e02a0afe90afe967fed0722bf722af12fe52cfe60fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 := dS 669 [0x4851d783180651d78318106b4d78239808678d8d398106239854e40864851d38785064838782185a63829854e416483878298463878298408648387823918648aa3878506aa387850806aa387818106aa38785810678239582a06aa78512a0648fa2a1d4060bfa24080669fa540806fa5408e90648fa25408648fa2184548fa21841668fa2410648a8fa2406a8fa240806fa298415fa2984106faabe2581064878fa21846fa23958106aafa51054878239318648aa783506aa78350806aa78318106aa783581067839d540806782289840860b2cb40806682cb4106a82cb408062cb984106f2d2cb54086f2d2cb184162b4ecb51067823928508678239281816aa78285106382cb54086382cb18416239cb51065978239580659aa785106c878234dc6492cb54086492cb184166838279416682792841668f2d279416833f279541668e3d279416fa27954086fa27918416279cb54086279cb18416486809230623987a2f10648380921816683809210668092281060922898106c81cd092316483878092186fa09258106092cb50806092cb1810609279398163809279181609279281816f2d092791816e3d0927918160923dde106092398141d668e1d241064878e1d218469a2984141d69a09298106c89a092106e1d0925810668254d410648f2d782184627b984141d6c80927b10609254d18106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 622 131 [0x1dfe65fe7bfe37ffed222df1dfe5a66fed5a99aaabca22fe1efe41efe484fe00fe481fedfc480fe1ffe23fe7efe1ffe42fed67cfeab22fe1eea1e5aeaeaabeaac00ab22feabea977fe94e0ddfb23fe5a4ac23fe1e40d6624fe24fe74fe00fe72fedfc71fe28fe70feca1ed7274f273fdd00fe6efefc46dfe442fedd27fe6efe6dfedd28fed6cfe63ffe3ffe492c0e02c5a030fb49c0049c7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 := dS 667 [0xaa25082a06aa21812a06aa21ad12a06aa25812a06aad0d5105aad0d512a06483817d218464838218418d68ce3824106d0d5b5841064838223d18166838223d1064828c3918166828c391064868239316682add3910648aa23181668aa2310668223d3106682ace41066822831e1066822b2f4106682ade28416682fad28106d8d2289810622898d7d106ea2f228410671d68228406228efe410668228bcd4066822873d1062c2d73d510622873d8b18166838271e416682392815aa22850816aa2281815685b22841629d382417a668382417a623950817a62391817a5aa2517a065b218417a671d6823406682373d106afe25410671d239510671d5b5410668259d3106c8259d3106596823910659aa21810659aa258106aa251dc062b0d39181062b0d3958106aab0d51055bb0d58410631db0d1841066822fd3416688ad2310623180d2f106c88ad231068ad23b9106682ad23106c82ad23106c809d24106dac5d21841668269d310668da269d3161ceda2318166838da24166823d9d1062318ba2f106c823d9d10623d9db9106682a5e31063824d298416382984132d66c2633f51061fe6c231066873e231068a2f39863d41629d49228416684b49284164b4918417a6684928f9416492873df91816fb228984164920bd18416d4e49228416697833d5408678244db940651d783508064851de878306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 638 125 [0x92fe0bd91fe8ffe08efe1ffedd0d0d4a60d4285fd3bfe0048bbc07a08a7a8a724fe30b90fe17fe3255f204afe284f8a8cfe17fe7b778ad1cfe600fed1cfe0b8afefc81cfe1cfeaaaa88447b282f8cfe7418feaaaad18fed18feaaaa8afe02fe6d02fe63fe5a40fe5b40fe4a78a3c0b83fe28fe082fe783fe82fe0d0d4a68a78a0baa07bf79706df129fe64fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 := dS 579 [0x12d23eed5a1612d2eee541672d7de2510672d62e67d51062367eb910612d275d541624c2f54081669233db9416233d5408e0d635e2321d08063c2f98d3510698d3521d106c1d98d3510651de84c310651d4c3181064851d682306486813d230651d68231066813d23106682321d08066948682346682321d10668230c2f106682883f3106682fb2f3106682dfe3106682852f4106682ab2f410648682331e0648682fad306682fad308068b2f234106239821d08162a2d3984086a9d8d239816d8d2398081668d8d231065b2f2398416a92a5e398164b2f23987bd463b2f2987bd406a92398d7d162398d7d08166823d7d106d8d39863d1062dce98d7d106e52f2398416a973e239816c82321d0816488be2510651d384c51064851d3821816483813d21816480cd2184163824c185a1648683825a166821f2f41066838231e10668d92f2410668382fad106b4d683829816382981de4162c8e984152c8e98410648683823b464838277d184648f7e382416486838242a64838d0d21846486838239166855e239106d1e382510648aa382181668aa38210648239182a5482391812a66823912a0648d0d239506d0d23950806d0d23918106d0d23958106d0d2391ad10648aa252a06]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 208) (nx := stop_x_4) (dH stop_P_5 652 103 [0x3a4dfe3a3a6b7fb746fe27ffe09d0367fe32003c28ff197faa5a1dfed28b2cfe060fe5a08b5a7a90e0ca977fe0990e077000e75aca19fe40dfe419fe8a7a07fe07fe28ef1efe31fe8b00bd17fe7a040e70dfe431fe41e719fe7748fe8ad48fe70dfe93fe92fed91fe78efe8ffe31fe93fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)) (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 stop_l_5_13))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 1331 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[4,3,2,0,1,15,9,24,21,19,14,35,11,22,13,12],[5,8,25,29,10,39,40,44,20,7,31,26,23,6,47,46],[37,36,38,45,42,71,63,56,43,48,33,41,18,57,61,68],[34,107,17,69,27,32,58,50,60,100,86,55,53,28,194,112],[142,52,140,91,175,130,65,165,49,246,186,247,236,179,237,96],[147,122,136,51,30,162,127,228,73,123,254,267,242,171,277,294],[218,468,977,67,1351,926,255,1259,451,281,871,1396,279,192,983,1199],[286,232,951,256,870,1592,301,1150,312,1151,153,1508,292,1152,489,75],[295,318,117,264,284,869,1624,744,995,319,565,742,1340,1337,971,1339],[1106,955,1450,954,953,989,992,938,937,941,979,1020,925,930,981,986],[1025,911,924,853,909,82,1031,910,917,908,906,484,900,898,896,1073],[895,859,888,121,918,1078,875,881,874,109,1395,1105,897,1107,1392,767],[1591,330,758,755,754,1131,749,747,746,740,737,739,736,741,738,1191],[855,1579,1759,1177,1186,1194,1198,1207,1241,1366,1076,1363,1362,1360,1361,1359],[1561,1553,1081,1552,1266,269,297,621,1289,1006,860,1148,663,329,290,212],[338,1346,1345,1341,1338,1336,1225,922,1537,1335,1333,355,1331,1347,580,1325],[1328,1324,1327,584,1348,1349,1350,467,351,388,1342,347,266,365,463,616],[579,1344,617,612,618,620,613,619,1536,962,614,629,1535,1547,1660,766],[765,358,1263,1265,343,1258,1261,1257,1260,643,379,1549,1550,1662,1357,1358],[666,562,1534,868,1551,1098,1226,1657,1231,1229]]
def stop_d_6_0 := dS 743 [0x2ac2f5410628961e541074dd28954107682892b4107c82892b4107a92898b54172898b1841620d289184107a9da22b5417da22b18416da28b541620dda254107a935d25410735d2540810735d218410635d25841062803f5410699e35d25410788d25410688d35d25410762361e51074dd6235107686232b107c86232b107a96238b5176238b508176238b18166238b181076238b58107dad623510720d6231810762351d0e07623c6d181076233ae510762282b1810762288b510762892b1810762898b5107da622b510735d625106688a2a1e4107684a2f23410768388a24107688a2416a07c88a2416a07a9b9d254107b9d25408107b9d2184106b9d25841062363e5408072363e184107998a23410792e2354080792e23184107688a623107c88a6231078a635087078a631817074dd8a254107688a22b4107c88a22b41078a28b1841620d8a21841078cd254081078cd21841068cd25841066855d23410755d254140d6e83f25410655d6235810755d28b541620d55d254107492f254106ecd2318106ecd2358106c862d2341073862d21841073862d2584107703f25410662d6235080762d6231810762d22b54080762d22b18410762d28b5410720d62d25406eae25410662d254140d07e0e234106e0e234103d0768234103d07c8234103d07382184103d07382584103d0762351a3e0762350803d0762318103d07]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 449 490 [0x66002c0e01e1f2c2c1e3f1e2f1e0f1def1ddf1dbf22cd0e24a260e21daf21e1bfecdfe2262d1dff11dbf4add0e4a1dff0e4a91d2f4a4a0a0a2e4a21daf4a20a0aac20bfe1d1f2c2e2d3322c1dbfeafa2c4afaea29eadeaea991d0feaea21dcf1daf21d9fdea0ea1e0220eea0220220e0dea4eafa2d0e2d0eac20bfed4fe3e2d23aa38caa6aabba5b6a6a2a1d8f1d7f1d5f4b18feda34da33abdda0e7cdfeda7727fe76bdada76b77dada2e727fe979da794aa36a4d6bbad115bba36aabd196aaa3b27fe19d3aa3cdfe1d2f1d0f19d1d1fd4feaa3ddaad4fe6a6a9d0030e0aaaa0daaaadfa1cdf221ccffaeafa3a8cfaea3499deaea97722deafafa4422fafa5afa1c6f3a1cbf1caf1c9f1c8fd0e2661e21c5f660e20e4a2d1c4f2efefaea11dea60e122dea0ea0022ea04b1c7fba7afa225233a1e33a3a32c2c22522e32e3a92a12a520e63a62e3a32c3a22520e32e3a4a0a11d4a0a990e0a4a0a4a0a0a110e0a114a4a11e24a0e24a0c0c24a111e20a0a41e0a1e48c8caafb91cc2d1c5f1c4f2efe2d28c225d4420e4345d4430e4224428c221c2f4b4b1c1f1c1c0eeb27a22fafa2d7afa5bba6a4fb6adbacc1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 739 [0x845e0762318145e07a0e68ab2410768b53f2341076838ab24107ab23b584107ab23918106ab2395810668baab24107c8baab2410768ab623107c8ab6231076827fd34107c82e1e34107fc2f2341066823415ad07c823415ad0768285d3106c8285d310638285d1810638285d58106684a2add4107687fe234107684a22841074a218417a0759684a2410759c84a24107994a234107684a623107c84a623107594a62181074a6251dc074a635087074a63181707684aab24107c84aab241076823e7d41072e7d541dc6c82370d406c82370d41076ad2318416c1d6ad23510722870d18410722870d584062d82f5410659270d58406270d541dc0762370d5080762370d1810762370d58066ad6235107ab270d540807ab270d184107ab270d58406c1d23510ed078dd2341068dd234181d0768234181d07c823481d06c8234181d072285410ed6228184181d0722858481d06623510ed0762350881d0762318181d076235881d066823bee41074cd6822b410768238b41668238b4107c1ddad235107dad238b1841723184190e07238b184190e720d682340620d6823410723acd410620d23acd410720dc8234107c1d2351d0e0720d062f2341076823c6d406c823c6d4107682365d106c82365d106682282b41072288b18416dad2285410720d228184107228c6d18410722865d1810622865d58106eb22b184107eb28b54107,0x62351262f0762350]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 484 485 [0x5bba6a4fb6adba1cc121cef4b1f9f2a1faffa8820a22d0e2880e2820e3b24a0e21e80e280e20e2a24a21cdf1ccf125fdc24b7afa5afa84b771c1cebeb4b2135f2135f20efa221f9f4bbaba1e214cf0e2baba22fa1e20a22d0e23b3b3e2fa22a2a3e21edf4aea0afe4c1def4a1f5f4a1ddf51f8f1f4f1eef1d0f000e5fd103f1c9f1f2f1c8fea7a221e04a4a1f5f4a1c0f1f4f1f2f3e4a1f5f4a4a15a1e24a1f7f1f3f24a3e2d302fed4a24c5e4a1e0441e4c442c2c44d0e5a444a45a45a0e44a4a22cda6afbda1f3f3b71ccdda0e70070010e03e1d31afe6bfeea3ea288d0eea444a0e4eaea00445bba04a4aea1f0fd1eff1c1c0eeaeb1e4a0ccf4a0e0ccf1eef4a4a10e4a7a4a4a0e1225e04ad4a4a00e4a02e4a005bba04dafb6addadacc1dda0e700710e41440e10eea1ecf1ebf01fe4ad22ea1e3f18af18afea44fe18af1d8fea1cbf0eead1e2ea44fe7a2aa324a0afe07fe0afe0afefa01fe0afe0afe20afeea1e8f0e17df1d7fea1cafead4a4a1e2fea4a4aea1e2fea4a1c1c0eea1e7fd1d6f0eea27a4a27a5bba34a7a4a1c7a22ea1e6f1a9f1d5febeb4a4aea1e5fbaba1e4a13fe0e4ababa4a4a90e4a7a44fe1e8f1e6f4b1e5fd0e260e271fe261e21bfe1bfe27fe220e624cd7ad6d4a4ad4a62e4a64a3b3b4a4a92e4a9971fe62d2c2c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 756 [0x351e90710d235150d076810d623107c810d62310710d6228581074810d63570710d6350870710d6318170710d6330d170710d635870610d6358170710d628517072910d351707a0d635106a0d635170710d35170bc710d231811a0705e235106b8d62350817b8d62358107b8d635170746d235150d076846d623107c846d62310746d6350870746d6318170746d35170bc7d1dd9235107082f6235107623516ee0768d1d623107c8d1d623107d1d622858107d1d62517a07d1d6f9510659d1d625810748d1d635707d1d63508707d1d63181707d1d63581707d1d6285170759d1d651707635dd51066231fd58107631fd517074862364d50762364d5080762364d1810762364d580662364d5810796e6235107623153f5107622864d5107596264d51076364d51707623518d2f076235081dd076231811dd07623581dd06d92352d51076862352d107c862352d10762378d5081762378d181662378d58107943f623510762300e58107622852d58107eb6252d5107628952d58107ded625106486352d57076352d5087076352d1817076352d5817076378d517076300e5170762852d5170768952d5170786d235150d07623519e2f076886d62310762398e106c886d6231076237d2f10686d6350870786d6318170780e63510686d35170bc78fd623581078fd635170772e6235080772e6231810772e23510bc73d2f6235107,0x6ffe23510710d6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 508 474 [0x3aa4d23fe231f0dfe222f9a9a230f6c22ef36fed36fe221f22dfca36fe22cf1227fd36fe0e7230f36fe36fe05fe05fe22ff136fe36fe220f122bf226f1ecec01441422afd229f6add2fedd1d11dd13d6a225f6a442e6ad3d2fed2fe6a6a11ddd2fe0034405fedd1223f1d4433e036a6a46a1221f6a02fed7220f4d1d346a32cfe3aa345bbaaa44b218f2a217f20ff18fe21ff215f093a214faa669dd3aaa663213f3992eaa21df212f9520df1a2f21cf0e5f21bf103f21af121df1b8f219f211f43a5c5cd5c5c206fdd1d1d0e35c5c3a3a31e6ad79301a7f4da1afeda6a6afbda216f3b711ccd1eda215fdada212f0eda1211f3e1212f771211f14d31afe43aa4dd3aa0dd1e3d335bba06a4dafb6addada1cc1dda0e7007441411aa2a20efda3320cfdda0e71bda71b1b720bf1b1b77dada1e7da7914aa36a4209f14106a20df207f11b1b9d3206faa0e1b140fca20cf1aafca20bf1b3f14209f207f11bfddd0301aefd3d5cd3d5c150f5bba6a4179f1fcfd111fcfd79971202f110a0a10d6f0e90e122fe1fef3c3c1fdf2a1fdfd0e71e0700101122fe22fe1e1201f1abb200f9bd0d1d0030e06a1fff0e06a3e06a06a6a3d13dfd9d2a2a10019b36a6aaafb1dba91cc10a6a5bbaaa6a41afe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 748 [0x170738b8651707b862851707c7db8351707b835170bc761c35170790d63517072c651706b82c651707660d51706b8660d5170725d68623107623f4e10625dc862310762fe2f510625d6350870725d6318170725d635870625db82318107b805e2351076235817cd0763517cd70762f6d50810762f6d1810662f6d581066f6d5170662f7d50810762f7d1810662f7d58106620e2f51066f7d5170646e623111d07623e5e111d07635111de907623517f2f070b623081a07623b9081a0769635081a07635081ae907edde8623107e8623111d0748e86231a07e8623081a07623013f11a0762343d11a07edd6231810762318111d0748623181a0762318081a0756d62310656d62311a076862311a0794e3fd6231073fd623111d073fd623081a0762395e11a076233ed111d076233ed081a0744e62311a07a8623111d07a8623081a076239811a07623dd2f10662358111d0762358081a07c862311a07edd3862510738625111d0748386251a0738625081a0738621811a0738623ed11a0738625811a0762285111d662285111d0762285081a07e8622811a0762281811a078863511d1a078863181a0688633ed1a068862851a0688635111d0788635081a0788631811a078863581a066b6235111d76235111dbc7623534d1a07b8235081a07e8b82311a07b8231811a0738b82511a0788b8351a06b8260d511a0710dd9235107,0xb86358]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 564 599 [0x3dd335d0e5d3d3a0e3025cf257f17af48fe11b5feb5fe661261f25ff11b5fe11260f25ef2a25bf256f19fe247f2a660033e00e34ffed1fefb1abb25af255f4ffecefeba9bd259f254fd4ffe0e704ffe4ffe4125df4ba444ffe4258f01e141d223f036a4d247fba7925df0fb19bd30177f1b3fe25af6a411db3fe691259fb3feb3fe11db3fe0e799711258f41141e14d0e1d1e4d413046a1da0255f6a411dda661254fdada11dda0e700744141100660032e0334d0e1d1e43016ef46a241f1524bfba24af5b240f2a1a6a51a05bba6a4bb1c9fedc4fed1a251f1dfbfb6adb5bba23ff15ba5bca2a1ca12a111a1db11ec11db5bdb1ba23ef16b250fd6feca124ffca1dd242f23df23af79fe237f224f7c7c5b5b48fe48fe7cdd48fe79fe79fe23cf237fbaba9b239fb5fe024cf495145b48fe01424bfba5bbb1dd48feba1ec124af1ba0141a12adba9b23bf15b014249f246f5bbb1c9fe2add2a246f71ec1dd0e7007441440e1245f1ba014c4fe1a12addba9b238f11db9db92a33a0d6feca3ca3dd2a6ca6771a0e71a7dd1e0bc2e06c6c23ff23ef92a30caca32ad98b62a96dd2a6ca6111fe011d11fe6650fe111fe11fe5e1d11fe0e7007415e40066003006e3119a06aca111fefbfbd11fed11fe50fe10eccd11fe0e7011fe11fe414411fe2e46a02fe06aca6a6afb0e1dbd50fecccc0e3d1d00306a6a031e6ad6a0e3f7fe6c,0x1e10263f0e3d3aa0d6ad8fe21fe446ad5fedd43043b030d008bd1e0dd05cd0e00e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 757 [0x6250e5107a961c2351761c2350817e861c2310761c23181661c2318107a861c2310761c23581073861c2510761c22851078861c35107b3e61c2510741e61c251076b61c2351761c2351bc71cd9235107b861c235087b861c23181788b861c3507b81c2351bc7b8d923510764e61c23517b8623534d07b8625e2f5107b863cd35107b802e235107b862350858d7b862318158d7b8624e2f5107e890d62310790d62318107a890d62310790d623581073890d62510790d622851078890d63510790df8d62510790d6232e510790d6351e90790d235150d078890db86350790d61c2351790d6235158d7b8f8d625107b86351e907b8235150d072c625081072c62181062c6258106882c65106c7d2c251062c2510bc637d62510648b82c62507b82c6250807e8b82c62107b82c6218107a8b82c62107b82c625810788b82c650688b82c65107c7db82c25107b82c2510bc7b837d625107b841e625107b8b6e2c62107b82c623e2f1072c61c2510790d2c625107486260d5107a96260d51076260d5103c76260d5081076260d181066260d581066257d510648b86260d507b86260d50807b86260d18107b86260d58107b86257d5107b8260d510bc761c260d510764e6260d51076260d51058d790d6260d5107b863e2d5107b823c0e510748b8635707b863508707e8b8631707b863181707dbb8631707b86330d1707a8b8631707,0x34eb8623507b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 624 489 [0x430daa014fe14feadfe02fe59dbdb17fed14fe29efdbfe14fe14fe29df29cf14fe14fe17fe17fedb29bf2a0f29ff79dbdb594d14fe794ddbaa3d300d3304df6fe276faad0a027ff302fe14fedd0adfe299f280f277f17fedbfe3bd3effed7b0e1fe6bfe414fe292f6acaca633aa06a03a6a6a63b02fe273fca617fe1b272f3bca6015feaa095ba517fe97ba6b95ba4d97ba4aa3a3aa03aa003daa0295f3aa33a02fe03a29fed29fe291f3290fdd02feddaa0336a02fe003ad29fe27ef29fe94afeddfe30327ef99d4afe28dfdafe1b1b4afe4afe91b1b0e9d4afe99004afe0cbcb9928bf0e97797d00328cf3328af3e04e30a0a7cb3d8fe2e0a6e33e0af0fecb1e3dd5fe3e0a00e1b9dd267f0e0a2e1b0a0a285f00e3ddfe798b5289f280f1b9dafe77905287f79077d284feffe282f7003e3d37d03d3d8fe01bef00a0ad5fedd27ff1baa267f33daa015fedaa07d7aa05d30d3aaaa0d274fe0feda53e1feda5d333a5da3214f5dadcfe33a77dda727af7d9fedada77dda0e7279f0eda77263fdada0e7d7d2e3262f3d1e3e0fe33273f3dcfe7277f272f97d9fe797263f33276f271faa15fe3262fe1fe0a3dd3aadda5d33a3d5dad315fed1b33a0e3aa33aaaa0e0fe6a6adfeca6addfedcfe1ba8b51dbfecabadafed9fe15b03a1ba03a1ba05d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 759 [0x91d62318176891d62310791d62285081791d622818164891d63570791d6350870791d6318170791d6330d170791d6358170791d628517072991d351707a2e635106a2e63517074848d62350748d6235080748d6231810748d6235810748d6228510748d3f2f62510748d635170762350884e0762318184e0748b8623ac0748b8623a1d0748b8ec2350748b8d923507b862e6d5107b862f5d51070bb86230807b8623b9080769b86350807b863508e9070adb82350807b82350850d0748b8623508748e8b862307e8b86230807b862343d10748b86231807b862318080768b862310748a8b862307a8b86230807b86239810748b86235807b8623580807c8b86231074838b86250738b8625080738b8621810738b86258107dcd625106b8dcd625107b862354bd07b862352bd07bc2f6235107ee2f623510748b86228507b8622850807e8b86228107b8622818107a8b86228107b86228581074bb86285107b8628f9510736db82285107b822894d5107aae6228510762c2d51066228c2d5107b862c2d5107b863f95107b82394d5107aae6235107623c2d510759b86235807b8628935807fcdb8623507b862353dd07b8628bd510788b863180688b8628506b8a0d635068848b86350788b8635080788b8631810788b863580688b8635810788b86285107b8a0d635107b8235cfd06b8ce2f235107a8b82310bc788b83510bc7,0x91d6351e90791d235150d0748]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 676 477 [0x7bdb2c9f3b117fe2caf2a12a2c8f03bd2a62c7f1b1b2a2a1b1b3b3b991b1b2e3b2c9f7b7b2c8f7b7bd2c7f7b7b0b0b10b0b11dd7b7b110b1e7b10b7b7b1e6ad36a6a110b03441afe6afbfb117fe971cc1971430d303300e303fb6a26feba1cc142c4f416c4d140e633aa06aa214faa411bb2c0f2bff2c3f1a1a1d2c1f6ad6acacad4dbca11caca7975bec2befcaca11caca2aaf2a2f2a28ff27cfba9b40e1bb2c0fd0e72a1f2a975bec412bff11a1ad2a9fdb2ab2fe28ef27bfba9b2befdbca1b330eca1bd72a0f1b7ca71b771a72bdf1e1b7d326ff0e1b236f0a2e1b0a0a3326ff236f36a00aa4aa302fe4aa32b9f033dbca2b8fca68b2b7f3b8b6db29ffca92b6f3bca702b5f902a8f02b4f902baf02b1faa0d2bbfaa0aa2b0fdaaaad0eaa15feaa0dddddd332a7f26efdd5c5caa0dd2aefaa15fe26efdaa4aa31eaa302fe43aaaa47411046a6a443aa3aaa41166299f6289f7150fe1e12adf16633effed001e32acf31d3dd3298f294f11288f36a234f6a6a32fe16a22ef132fe290f6a22dfd32fe50fe29ef628df722cfd32fe72a8f1e32fe11287f74432fe0e122bf2a5f17007270f22af7d00dd229f1d234f6a286f346adbdb44300e40e6a030e6a41e6a4f0fe1d4428cf225f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 743 [0x386251f8074838625707386250870738621817073862581707622851f86622851f80762285087076228181707635e0d706635e0d1707635b2d7066ddd5170667dd5170648649357076493508707649318170764935817076492851707fb63517078863187068862857066359b706886351f8078863508707886318170788635870663519b7076ea517066ca51706686d823107c86d8231076d835087076d831817076d83587063a63510648e86b62317686b6231076b62398107c86b6231648386b62517a86b62281076b62793517886b6358107f1d6b6351776b6351f877486b6357076b63508707e86b6317076b63181707db6b6317076b6330d1707a86b6317076b63581707386b6517076b62851707296b3517076ef2f351707bce63517076b62351f87a86cd6231076cd623581076cd63517076bd92351076b6351e9076b235150d07c7d293517076351e9e066351e9e7076350dd7066350dd1707635cfd7066c9e5170663ce51706f8e62334d1074f2f63534d10763534d1e907a862334d10762382e10678623534d076279351bc78863534d10788650e510663517b2f7076351f87bc734e63570663534d70663534d1707db63170bc7a863170bc7fae651706650e517062935170bc762351f8bc7623534d70791dd9235107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 715 610 [0x8dfe37b7bdd2aca8efe67bcaab6a6acacaabab11acacaab6a111a19b1eca6a6acaca1e4303446a46acaca6a6acaca1e031e06a1a1a6a6a1a1a3a3a11a303a336a8cfe7b6a6a8dfe6a7bdd8efe17b0e10b7bdd37b303116b3cfe666b13cfe3cfe61cc2e100660030066002e3abab6a6aabab66abab3e66a6aab6a119a0ca13cfed1fe1abb8ffe90fed3cfed3cfecefe9bd91fe92fed3cfe0e70074193fe0e45494fe01e14600fb19b1d30177f4d0e1d1e4d41300e3446a644d0e1d1e4301e316ef46a23fe2dff9a172f44172f2defd172f0e70074141144141e1d44306a2e46a6a2dcf112a712ddf2daf2a2a2d6fb2fe3e2ababa2d9f3302fed2dbf2d8f6a2dcf2d9f7bca7bd7b7b2d7f0b1bffdd10b2d5f4d7b7bd6ad0b7b447b0302fe14d2d5f14d296f602fe02fed21fe2d3f006fe503acaca6a6a1eca11a11a0eca6a6a21fe21fe6a6a21fe21fe0e136a1e11a19b21fe4caca6a6acaca11a11acacad6a0e11a19bcaca6a6acaca1e43046a46acaca6a6acaca1e03006a1a1a6a6a1a1a3a3a11a303a336a2d1f152aba19aca41a6a51a2cef14ba5b3e2a0e12cdf112a4f112fe12fe110ebc20fe19acaca66000e3002e3d03aaaa1ca19b25fe0044caca44ca047bfb4e4caca66caca2d0f1ad1acaca2ccf7b62cef1a19b0d3a0d10d50d19a1a1a331a1a0e51a3a300e300caca00caca1e031e05c425fe4d506fe3a04d06a7b,0x92a3a3a08afe7b0e37bdd2a67b0e70b8bd1e0ca2e06c6c8b2eff92aca0caca]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 737 [0xe86281706628181706db628170662830d1706a8628170662858170614d628510662851a8d0636d6285170762894d5170762835087076283181707386285176386285170714d6351066394d51707f1db5d635107b5d63508707b5d631817076b7d35087076b7d3181707ba63508707ba63181707640e351065963508707596318170759635870659386517076351dc7076c2e3517076351740d076350876a076318176a07689350870768931817076893587063868951707da635170763c0e5170729351f806482935706a9293517072935087062935081707e82931706293181706a82931706293581706382951706292851706b5d293510629aad3517077ce293517072935170e9d7bce293517072974d5170629d4d51706296351f80748296357072963508707e8296317072963181707db2963106296330d106a8296317072963581707382965170729628517076aad35170774d6517062974d6517076d4d51706296d4d51707a6d6231f807623f3d1f8076235101d070b62308707623b9087076963508707683d3508707e86231f80748e8623707e86230870762343d1707623181f8074862318707623180870799623106686231707a86231f807a8623087076239817076235c106623581f8076235808707c86231707]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 755 866 [0xf336f032ff32ef033328f325f21fe21fe322f31cf44dd4345f341f44335f0044140f031bfab6e4dab06fe503aabd44abd344f340fababdd334f32df32afab327f324ffb0e5f321f31af4d1fed33df339f506fe5ddd1158b55118b56b0e5d56bddd6bcefe506fe6b06fed06fe333f32cf329f6b326f323f1e06fe320f319f5d4d4450551105d5d55450d0d00d06fed006fe006fe332f2e006fe06fe011bf22ff00318f3addd335d0e5d3302e3add3a00dd00d008bd1e03a1e05c0d0d5d0031e03031e06a0ddd06a3a031ef25fe2ccf006fe503a021fed02d3fd506fed3a031df7b03a0d0d008bd1e0d2e0dd05c0e3addd335d0e5d3ad1e300316f6a25fe10b30ff2d8f25fe6a6a0bd314f0b0307f6a6a6313f0b30dfca30bf306f18b50b11d0b30cfca30af305fdd739fe2d7f1442e39fe744d111bf2e11e0b14e0b441e54455308f302f44105d11022ff100304f770b3d0bd339fe0b0ddd33040d008bd1e02d4f2cbf05cd4e0339fed3fc3add335d0e5d3d0e3a0e377d08b56bba55b2f0f6b5bba46a1180f88fed89fed85fe2fcf0b1d170f1abbddd4d8b5ba5b7b7b2a0e17b2a0e10b5b6b2eff6b2faf8afeca8cfe7b112f9f17bdd2f1f2eef6b2ecf2e9f9b1f8f6b7c7c5b5b1e9bd9b4dfe15af1efe042f7f2f5f5b1171f88fe2add2a2f5f50e10e7f5d11505541412e41414140e12f4f1ba0489fe110b0bdd51fe2dff0b11,0x8b8b1a1a661a1e8b7b1a0e8b1a8b1ad1a1a661a1ad1ad1a1a3afe36cf7efe1a2c7f32cf7b1a1a0e0d003a1e039fed0e8b1e01a1a001a1a8b8b0050e05500b0e0d0051e8b39fed8bd8b8b08b001a1a001a1ad01a01a1a2e01a1a00b0230f0d8bd00361f1e0368f3e05c1e0d008bd1e052e05505c369f0d0e5c0d5c030fe363fab3afe362f6b6e030e00e30d5d361f3add0d8bd00d1e0208f1e05c05c005c1e032afd329f0035ff5d00302e40e3aaaa46fe1abb46fe9bdd46fe446feb0fe04446fe46fe410ef21df035af0e4500414dd1a50fb19bd0305c600fb19b30bb1ad9b42fe69fe342fe354fca7d42fe042fe96fe0e042fe42fe353f0e0ecec0e010ef0207f11d3dddd0436ad5c5c0034ef34df0034bfd0034bf346f342fdd33ef33a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 716 [0x83e635170763508f8707bb635706bb6350806bb635087070b630870663b908706f9d6350870772d6350870763508728d07615d350870790d635087070ad635087076350850d7072cd635087074863508764863508707bb635106bb6351707bb635081070b6308170763b9081707635150d707e8631f870748e86370648e8631707e86308706e86308170763aed17066343d170663181f870748631870648631817076318087066318081707996317066863170648db63706a9db631707db6308706db6308170763f0d1706486330d7066330d087066330d0817073bd631706f1da8631707a8631f870748a863706a9a8631707a86308706a86308170763981706635c105635c170663581f87074863587066358087066358081707c8631706f4d63105f4d63170638651f870748386570648386517073865087063865081707e83861706386181706db386170638630d1706a838617063865817063863b51707386512a707380c5170638cc51706483863570738635087073863181707386358170763b3517070c351706cc3517066354bd7066352bd7066cde3517074ed635706635a7d706635a7d1707f1d628517662851f87662851f87074862857066285087066285081707]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 887 1133 [0x52dbf9a9a1270f0019a551055149a4d4d445d550e45503e533bf4311f001a3abf3a7f19b033af441a1a42e1a40b1a0e41a004d10e400d9a5dfe1e1a3a6f1abb2e1a001a1a339f0b1149a5efe3a8fbb19b1ad1a1ad1ad51fe9a1a1a35df358f2daf1a338f0b260f231f0e1a11a1a10e1a01a0d1e736ef2e00bee141a4d4d0e74e0337f40e1d14140e11a3a4f31a51a336f01ad1a1a62fe1a1a399f1a2d9f1a335f7b0067fe389f1a2bfe331addd2bfe68fe7afe1a1a53dca2bfe66caca398f1ad1a334f7bca30fe6dfe388fd66efe1a50e1a77571a0e51a0e51a5dcadcaca661a1ad1ad1a333f7b1a1aca3afe6afe387fdd775700e5d50e1a51a1a771a1a0e51a3a0b00e53a3add775700e5dd0e5d551a51a1a771a1a1e71a332f0b7700391f390f1a1a6ffe386fd3385f51ad70fedd335d0e5dd3a0e34bfe0e3a3d33dd335d0e5d53f9fe553d0e53372fe073fe37df30fe82fe37cfd3afe74fe37bf70b0fe96fe383f476fe37afd33dd0e1d3a3a1d3a4bfe3a3a77fe3ad3a2e6add335d0e5d3f9fe3a3a3356f53a3a0e3caca00caca1e0ca005c44caca40eca1e4ca045c5ccaca443043fb2e4caca33caca0e51acaca3a3351a19b3e00e8b7b8b1eca8b3a3acaca0e078fe0e8bd3e032ff030ff1a078fe31a8b376f8b1a32ef00caca00ca1e07bca4e0cad0066caca373f1ad1aca30fe36df7cfeca2c8f32df7b067dfe1a8b1a,0xa0dddd1abbbb1ad69fed6adfe3bddd170f3b1abbdd66bb1a25fed221f2c2f43e1f445cfe5bfe41a6ffb2e4634fe28fe10fe1a2bfe01abbdd641e63bff9a2e66a6a2e63b3b03c7f9a3c1f3acf347ffb39b103d43c0f9a3dff9afb6add5afed1a9bd9a5efed54fe13bca19b25fe3dbf11a8b346f1a6b11ad1a1a2dcf1a345f7b0e1a10fe1a34fe11dd10fe1a34fe1a10fe1d19b1a34fe661a1a344f7b0e1abb1abbd61abb9b11e1a1156b1eec58b2e50b1a1a111a1a1e10e1a8b8b1a1a343f0b113d6f1ca3d0f16b376f342f1ad1a1a3cff1a62fe1a72fe0e1a2c9f341f7b0e1a28fe1a11a38fedd28fe3ccf1a68fe9becdd1a28fe661a1a3cef1abb0e1a340f7b1a1ad654fe1a19b6bddd6b2e9f39bf375f360f6b6b315f6b11e9bd9bdd4dfe1efebdfe374f33ff15afec11efed1efe9b9b44399f04314f3c6f10fe1a1aab4e4dab03a19b44abd398f373fab313f3c5fbb0e1abb4d1abb9b16b6bdd1e11e9b397f372f116b312fdd441a1a42e1a40bab6e4ab9a1a1a0ebb2e1aab0b49abb1a19b551a1a59a58b50b6b50eec0e5003bef9abb00513b8f01bb033ef3bdf3b0f3aef1447afe041a8f38fe10fe410febb2e41a43bcf9adbb0519b44dd6efe7dfe33df171f57fe59fe0ebb3affbb1a0ebb4d5afe3b4f1a9b1dd38fedddd1e1d3aef9bd1a1a394f393f55370f1133cf0e7fdd09a0d59a5d1159a392f50536ff2e05d5d5,0x7b466abb1a78fe34bf1e6abab66ab0e6fb3e63e1f663f5f9a1e6fb2e63b3b43c8f9a3f6f3f2f34af1abbdd10fe5cfedd39ff377f349f180f57fe59febbddbb1abb1a5bfed9a5dfe1a1add1abb0e1a3ecf3ebf1a1a348f0b3e7f3e4f1a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 713 [0x886f5d5106880b63081078863b90810788635150d0763508101d0788635101d078848e86310788e86308107886343d1068848631810788631808107886863106886380d106a988a86310788a863081078863981068863580810788c86310688635c1068848386510788386508107883861810688386581068862850810788e8628106886281810688a862810688628581068862894d51075de628510669c51056289c51068869c510688628318107639c510688596318107886351dc078868931810788da63510788635819b0788617e5106886305d081078862805d1068863d3d08107886308d10688628d3d106886ea508107886ea18106886ea581068862ed5106886ca508107886ca18106886ca5810688633d51066ca510b6d6886862310762380d10688c8623107629c51068868bd5106887863181078867935107889a651066235819b0762ea50810762ea1810662ea5810662ca50810762ca1810662ca581066233d51066ca51092d6604e51706639e5170645d635f8707a6d631f870763f3d1f8707f1d486357648635f87648635f87074863ac7064863a1d70648ec3570648ec63570748d935706486d935707ec351706d93517066d9351707635101d06635101d7076e6d5170669dd51706602e351707fdd6517066f5d51706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1017 1114 [0xffe8ffed11d0ffe66110ffe0ffe91fe1e70e1d0ffe0e700ffe0ffe1194fe01d0ffe000e166000e3000e31cfe03aaaa124fe090fed11d24fe661124fe24fe6692fe0e1d24fe770e1d24fe0e7024fe24fe119c9c01d24fe000e1006600332e6002e31cfe00e32e42e619c331cfe630e631e6a4dfe40bf409f9b11ba9a0e6112e7f9a0e71151fe40cf2a40af408f52a66003003032e03030e00e366440e34e46cfe3a4aaaa40ff640ef72defd307d4434d01e4aaaa44d5ba79193fe10ffe8ffe6a411d0ffe69191fe990ffe0ffe11d0ffe0e79971194fe4114142e1da090fe6a411dda1e6192fe3eda11dda0e700710e41440e10066000e32e0336a6a42e61e4d433046acaca00caca1e031e05c1a1a331a1a0e51a3303a3a0e31406f0351fabcafb405f1bb8b350f6b1a6b404fd1a53d0f1379f34ff0e47b2e42eca4abcaca44dd34ef4316f5e4caca3dbf3d6f10fe1a3a4f034dfcafb6a441a1a42e1a40b1a0e41a00466fe3fff2e410fe38fe443a3f0419cfbb0e41a2e465fe64fe4463fe0d4d4efe0e4d05fe0e461fe4dd61fe443d9f3d4f443a1f044d03e2f2e461fe4d0d44efe0e160fe1e45ffe4130d40e6a0e03e2f003d8f3d2f1e03a0f1e0f7fed0030f7fe4ca6a0ecad1adffe1acaca05afca11a3c9f1a19b34cfcaca00caca1e03005c1a1a331a1a0e51a303a37b7bcaca33caca2e030344caca44caca1e4300445c,0x66440e64e4d04aaaa7bfe9a9abb43dfda0fea8fe11a1ad119a290f0e29fe1a46ad1a119a1a41bf418f414f9a9a1d19aca9a9a1caca1e9a10e9a779a711ec1ecec0e15b5b43af75fe9a11dcaa8fe19acacadd430f42ff424f422f2aaf239f119a9a9b4dfe417f413fbaba9b9bd1123fe9a2e612e7f19a0e1412f70e10437f1a07123fe3bff7bfe9a1bbdffe3a8fdd1123fe9a1e742ef2e1d11ec2e15b5ba0fe19a1a1a3b4f9ad9a9a2ddf9a2a9f238f9a9a119a9a41ff9a9b51fe416f411f9a9a41ef9a41efd2e70071441df9a9a0e4ec4415f044410f52e1475fe9a73dca9a79acacad677d9a669a9a60e7ca4e69a9a1e79a79a9a771a7392f9a3e79acaca42df61dfe660e9a1dfe8b0e642cf1dfe2e69a9ad9a771e69a9aca2e642bf427f63b3b0e70d7071e042af00e736ef709a9a09a9a0e09a9a2a8f0e036ff9a0e0429f00993aaaa426faa66003000e31cfe03aaaa060dd767d9cd700d9c3662e09c7700e632a6f001e7303d31dfed1e032e09c77033aaaa03d366004e600341cf733419f70e02e371425f7d1e03032e03032e03e3d9ad19a03d421f635ffd036addd9a7093fed66000e3002e31cfe03aaaa19a1a1a66000e300770e3d00e319abbd1123fe9a660e1d11ec2e15b5b66000e300770e3d00e31]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 743 [0x5931d65106623581dc07ba6251dc076c2e235810762321e140d07635140d7ed0762351b7e0762318140d073ad6231066862316a0762358140d07c862316a0762285140d0762281816a076862893107c862893107386289581072cc89510662895140d0762891816a0709d625106da62350817da6231816da62358107da62516a072f0e35106d5d63508107d5d6318106d5d635810663e2d50810763e2d1810663e2d58106386e2d5106623c0e58107680a6231070a62398107fa2f235b2d06623ebe106d94923510748649231817686492310764922850817649228181664928f9510748fb623507fb62350807fb62318107fb62358107fb62285107fb2dd625107623508c0d07623181c0d070b78623080778623b908076978635080748e87862307e87862308077862343d10748786231807786231808076878623107a8786230807786239810778623580807c87862310748387862507387862508073878621810738786258107fa625106786228508077862281810762cb5106a9627935176279350817e8627931076279318166279318107a862793107627935810738627951076279285107f2d62795107e3d627951079a625081079a62181069a6258106e1d625106a9627b5107627b508107627b18106627b581066254d510688d935106886d935107886e6d5106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1089 582 [0x9ba79142ad0e92a3303d2a7462f2a422f45df45bf358f45cf45af96fe7459f464f0a0a7d0a0a1e50e3356f330a3461f45ff43460f463f79d1e0aaaa045ff3efe69fe02fed3efe9460f421f354f91d2f3efe3efe1b1b0e91b1b90a0a3efe9353f2a145efddd30a0af0fed1e0a420f352f02fe02fe187fe03fb6a011d87fe799787fe87fe0e1cc11babad87fe0e71e072e14411014baba92ffefb6499d2ffe1cc1b92ffe2ffe99d2ffe99442ffe2ffe459f92ffe2ffe991b1b9d330eaa0e3ba42a5112a1edb443046a0e46a6a46a6a030e6a46a1144504111e411411458f457f8cfe16bdd456f12a8dfe0d2a68efe2a2a6455f2a2a627fe1e2a1e3bd3aa4fbfb6b971cc97140d30303fb6a26febacc110bbf0bbf83fe56fe0e8a6a2fbf2ebc978a8a81fe3ebc44df2a447f444f40fe40fe10c9f0c9f83fed744cf2a970c5f0c5f56fe0e8ad446f443f8a8a81febcbc1b1ebc1bd44bf0ebc71b8a8a7450f1e1b5d33a33aa0e3abc44ffbcbcfbfebc944efbcbc0d8bd0032e05c5c20fe420feabab596bd0e20fe449f448f40ff6b20fe20fe17fe17fe44bffbfe7959d20fe79daa3d3aad0aad3a3947feab3499d47fe40ef6b47fe47fe91b1b9d47fe774447fe499445f9971b1b9d40df3a0eaa0e3ada503345daab3477dda7442f76bdada77dda0e70779744740e7d0034e03343cf43bf44432f0d03e433046bfe66000e64e0aaaa,0x7d44468f2e41e3d52a92a35af00d990e72a7467f35d3305bbaaa0e73b16b7465f7359f4b4b5b5bbaba0def466f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 725 [0x38d9235107483862318176838623107623b358107480c2351070c235081070c23181060c2358106482cc351072cc35081072cc3181062cc3581068c2f6235107635a7d16de07ec2285106d922851066d922851070b6228081076962851066962850810762851e9066285081e90762285150d07686228106a8622808107622898106eb622850807eb62281810733e62851066cbd28510662285087a0762281817a07ced622851074b6285081074b628181064b628581064b6517a066285104d06628f9508107628f918106628f9581066288bf9510771d6285106eb6f951066228f9181074b6f9510636d62285810736d62517a0736d6f9510662289cd5107622894d58107eb6294d51074b694d5106686228310738622858163862285081738622818160c22851062cc285106eb62350807eb62318107eb386251076235087a076231817a073862517a07ced62351074b635081074b63181064b6358106635104d0663f950810763f91810663f95810671d635106386f9510662394d5810768ba623107c8ba623107ba622818107ba6f9510662326d1810731d6350810731d631810631d635810631d6285106a9693d35107693d3508107693d318106693d358106693d2851065968623107623d6d10659c862310759386258107590c2510659ba6218107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1131 942 [0x1e0d00ccf33e05c009dc7cfed0488f3aa99ddcdc48af489f7efedc9487f9dcdc60e1bdcdc9969dcdc99000edc009dcdc00e9485f9d0e31dfed00473f002e1dfe2bcf0484f4e01cfe00aaaa0d9d3e099030e901cfe0e00e3627fedc455f69966003300aaaa0303991eaa485f483f09369fd15feaa669dd369f632bbf399aa663482f3992eaad15fe3aa0d99481f9aa0e3669d3300632baf3993eaa43fe47af475f7700702e90e792a3a30fe33aaa3ffed2a9b1fe0e73afe992a2a1e91e63dfe60a0a60ad0a0ad0a7722fe0e0a47bf34bfe33472f0a6e30a0a72cfe3347df0a554e3f9fe330a3aaaaabab3b16bd333a3bab26febab1fe3b16b3ad92a33a3bd302fe413caa3479f6a411d3c3c9973c3c0e1478f11baba3c3c0e71e071e1477f011011baba4d0e1d1e4d41303440e6a9dcabd33aa99ddc6b6b474f6bdc9471f9dcdc6977dcdc9969dcdc99440edc949dcdc40e921ff91dfed44473f040e1dfe2aff421ef03e4aaaa1b1b9dc33d3a3a1e1b3993a3d1e31e9470f46ef46ff46df471f646cf9d2e43031e96cfe42e373b1da03afb6a3a11dda6646af0eda0e1cc11babadda1dada040eda1144dada11baba660030e03300336cfe03aaaada503345dafb3477dda746cf7ccdada77dda0e71e0744740e7d0034e033424fda99baba1b9423f35ef9935df469f2a52ab0fe8bfe50a0a7d377fe2e30e0a30e0a1e346af463f,0xa0a72fe9afe0e943fe4a1f4a0f972a383f149afe73feda130a1afed1da3ffe0a3a82fe6a3ad0a11d0eda3dfe0e0ada174fe1e112feda2e122feda10e22fe8bfe0eda176fedada5e137dfda50a330a5da3a0a37cf33a77dda0a0a70a0a770a0e737bf60ababa2cfeda70e2cfe7464fda1e737afdada77babaaa31a6a51a00660032e01e3dbdb0dbdb2e0d0aaaa3aa377f78b99fe2a2a9a9a79a2e3002e3dd3aaaa79aca0d0e00eca1e03a1e07b1a38b1a092aaa00e2a43fe2a456f42ff374f493f48bf2a2caf3e2add7dfe7099fe2a92ad992a2a2e742ef370f9977dd99488faa496f487f6495f660030e03300331cfe03aaaa0d8bd003a5e05c7cfe492fd2ab1fe67efe491f490f486f15feaa093c492f0348ff3099d3c699491f663c3c2e648ef963b3b3c3c93c3c0e03c3c9481f0048df003c0e099330d0e9d1e0d5e0d008bd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 732 [0xe86d92310748e8d92310748e8623081769e86308107e8631e906e863081e907e8623150d07ec231810648ec2318107d923181066d9231810748d92318107486231808176963181066963180810763181e9066318081e90762318150d07486862306486862310768623080668623081076862add3107a0e6862310768623a1e1074cd6862310768d2d6310668d2d623107a9d68623107686a2d31066862a2d3107ebd6862310768162f623107b5e686231076862d5e3107992f68623107a8d923106a86d923107a863cd3106a8602e23107a883e62310769a86308107a8631e906a863081e907a8623150d07a96239816623980816623980810768623981074862398107bed623981076239863d107d72f623981074ad23981062398c4d10662398c4d107623dbd106ec2358106d923581066d923581076963581066963580810763581e9066358081e90762358150d07c86230816483862a1d1074838ec2510738d925106386d9251074838d925107483862508170b3862081076938650810738651e9063865081e90738625150d07483862181668386210648a83862107a83862081073862981538629810638623b5810738677d510638625812a0748380c25107380c2508107380c218106380c2581060c2512a0648382cc5107382cc508107382cc18106382cc581062cc3b5106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1188 837 [0x583fe7bfe57fe5afe88fe1d1d12c0fc9fe114c8f4c5f2e2a1ba9cfe99fe59fe1dd2a2a4b1f4c7f4c4f2a11d2a35fe38fe45feba1d5110d0f1e79117cf7112fedd11d0dfe1e7498f0e13b6f1e112fe0e1dd112fe11ddb114b0f4adf77497fdd7711435f3b5f1e11e790e1443e2a442a2a0dfe0dfe0e7007115ffe41141e1dbdb42edb44db4d044799a9a11e9a71e1ec0e1ecec0e1baba4bef19a1a4d40e1a141a0e42e1a40b1a14bdfd51a4bcf1baba42a2a56fea0fe5dfe5efe89fedd2bffc4feb2fed5e2a35fe3a3f2a74b8f9dfe63fe0dfe70edb4b2fdb432f3a0faaaa00dd0a0af6fe1b34b6f3a1fddbd32a2bfeaa39ff759cfe2a2a79aca3a30e1a0e51a3a7b00e3a1a351a92aaa3a4b5f0e2a81fe75fe62fe68fe8afe2befd6fe1e2a1b1b9bfe4a6f0e2a772a35fedd1b1b2ad2a2a430fbdfe0e2a43fe4a9f4a5f72a4b1f1e2add7afe35fe7d2a6efe759cfe2a9d35fe2a2a0e7394fae7d05ee75d2a2ad772a2a2e7393f2e7d0e90e7391f74acf74a4f1e1b5d33a3a300e35390f95fe9bfe67fe0ada53d0a35da6dfe33a3ffe0a30ad0a77dda66afe0a0adda660a3dfe0a770a60e0a22feda0e76ffedada1e722fe7795fedada1e71e0a331e0a7d0e370fe5e34a6f389f0ada530a30a5da388f33a0a0a3d0a77dda70a7387f660e0a770a1e62cfeda0e7386fdada772cfe74a4f0eda1e71e0a7d0a0a1e52e3385f330a3,0x593d9fdb133fedb34fe0e2a9a9a1ca510e1a57b1a0e51a51a11a1a55b52a5b11e8fe0dfe66160fe0e112fe11e9fe9dfe64fe0dfe10edb4eef1edb458f43bf3d2fdb29bf112feddbaba17fe79db4f0f4b6f3d4fdbfcfe12dfe28feaafe45fe45feaafe9a11ebfe0e9a119a9a11cc2e1babadecfe19aca6b10e1a6b1aedfe0e1a6b7b0e1a1eefe51a1baba6b0e2a457f2a2a4e4f4dcf2a2dfedd2a2a2dfe4b5f43af3ccfdd2a2a2dfe2a2add2a2a4ccf2ababa4e3f4dbfd2aa8fe54fedd45feba5b0d8fdd26fe2adadddd4b4f49bf23fe9bddbaba119a9a4d6f4d3f9efe9bdd9efe26fe2a110fdd0dff0dffdd4b3f49af1efe9bd162f4cbf59b9b9efe1efe162fd0caf1efedd16cfd26fe2a0dcfddba9bba9bd073f0eaf4b2f044d044fcfe33fe433fe33fe4591e2a440e2a54554ba42afefe9a1bb4d45505198ffffe51efe550e45bb14cefd1a55b4b5fe5b437f3bcfbcfe4c6f2a2a45fe2a14ff2a2a7752a112a2a0e12a2a4ccf2a12a5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 751 [0x5840668b3d23410738b3d2184161bd23181061bd23581061bd2285106c878d823407e1dd825410788c8d834107d835c4106d89c54106ec23ac106ec623ac10790dd9235107e4dd925106e4dd9235107d923e13f5107b1ed925106e4d6d925107b1e6d92510748e4dd925107d923ac106d923a1d10648e4d6251076d923ac1076d923a1d107ecd923510712d62351612d62350817ec23508107d9235081070b6230813c7480b623081748623b9081767d63508107691e350810762e235081072dbe350810772d623b910772df9d6251076215d3b91076215d5128d07dfd635081076301e508107a4d623b91079ad6250810762e8e508107696350813c7694863510769486350817690b63081076963b91066963b9081076972d63510769615d351076963508e0d0769639be0810769637ae0810769644d50810769675d50810769623b910769a4d6351076244d5081076275d50810785e63081e9076374e081e9070b631e9060b63081e90763b91e90663b9081e907e4e35081e907623b91e907696351e907683d23b9107683d351e9070b90d62310790d623b91076990d635107f8d625081076232e5081070ad623b91070ad6351e9070ad90d2351076220e50810762e7e5081072e2f623150d076233a2f150d070b623150d07623b9150d0769635150d072cd623b91072cd6351e9072cd235150d0748e8ec23107e8d923106,0x3a231841073a23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1269 500 [0x2deffa4adcffe80080e141144251bf7a51afbad0e21e63b3b3e2fafa11d0e25b0e12242e21e401eac2e233ebeb82b2b840e1660e2b0e30dfe0dfe42e0dfe46c66fe442c4f46c6c3fff2c4f446c60d6bfe44f6f4f4f4d2f4c1f441f3faf33df6fe0e0d3fe4f5f4f3f1e00a0a00d2e0d3fe0aa33fef516f515f3dbdb42edb44d04433fefcfe444b8f044d0443fdfda53d3feda05961fe33046c1e40e2ad513f2a50cf410dfe04efe6a433fedb3e2f50bf4dd2a5cfe0e2a2dfe5bfeaefe45fe45fe1da511f3fb6a45dafb6a41da1b3aaffe6a3a5da3edf33a3ecf5d1b510f3efe3ebf50ff50efd31daa3fb6a49dfb6a420fe50dfda8a8a9dab505f45daab34d9aaafe9a16ad4aefe6a4fefe9a9abb54fffaefe0e9aebfe2e9a2c3f251f1e9a9b85fe502f9ad508f507fbabad4befecfe11a1a501f9a13a19aabab19a1a1a19abb51de5fe01dde6fe3a85fe2a5504fdad34fdf1de5fe6a01da0e6fe6a3aab11a1a51a9ad51a1558b51b5ffffe5d551a5bb14cefd1a1a9a0e1a1d1aedfe2e1a4fef0b0e1a9a4bdfdeefe5e7fe5d10b119ae7fe1a1a503a2fcf9ad955b5b2fe14fe4fcfdaba1a4fbf34f8f9d3e9fd01b295f5da3e8f33a3e7f19fe4f9f4fafda19fee7fefb1a1a503a1b6a4f7f1d3e6f6a01da03e5f6a3a5b5ba5bba1a5b5d4bcf1ba1a119a2c1f0e29fe3e4f9add65fe0dfedb10dfedbdb43cf3d8fddbaba0edb33fe,0xdcffe193f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := dS 741 [0xc82893470738289584707da23540877da23184177da2358470748492318477994923410749228540877492281841774aecfe25410748e878347074878318470778398417077835c4106c878341707f4d783410648387854707387854087073878184170738785841707fa5417067828540870778281841707480935706093508706e80931706093181706a809317060935817063809517060928517061cd09351707093517060e7889923410788682347072380d4170788c8234707235849b7072ea54087072ea18417072ea5847062ca54087072ca18417074868d8234072398362f410738d8541e9074838d82184176838d82410768d82284107d8228984107d828f918410722852e184107d83f91841072352e1841075968d823407d823d6d4107218e3184107d83aed41707d8343d4706d831819170799d8341707d83f0d417073bdd8341707d839841707c8d834170738d8184170738d830d4170738d85841707e8d82841707d8281841707e83a341063a3184106a83a341063a3584106383a541063a28541063aa8e3541073a35410ff2f73a1ed541063a8ae54106f1d3a3541073a3541f8073a3519106e83a3417073a31841707db3a341063a330d4106383a5417073a23184063a22854063aa8e2354073a1ed2540699d823410768d8234707c8d82347073a23540807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1310 451 [0x358f96fe4acfe69fe91bdacfeacfefa4a354facfe2b353f81549f8cfe7bd548f2ecf18dfe7b7b6d7a8efe7b32cb7fe2afeb8fe5a51cd7fe52b554453ff82e45aebd0fe82b0e812e42afeb9feccfe52fecbfedfa55fecafe8fabafec3fedd330e5d0e5d3a3a53fefabbfe44b7feb8fe44b9fe0445a5e45aab07fe07fe5aab0e5a52fe53feabfbd07fe1158b555a0e55a5d5a6b5a55a6b0e5a55febbfe6bcc5a5a45a445055d5d554545a45ad5a840e5abafe040e5a0e45add335d0e5d3a300e30e0d008bd1e033e05a55a302e9f536f534f9b9b4dfeeb9a69a9a2e7f51febffeebc0fed2b93fec1fe8ffe16dc1fec1fe91fe44dc1fe0e82b581e494fe142b90fe16d4a92fec2fe20e84afac2fe7b87bd51bf7a887a2fa8fa8fafa1527f1810e05fe5a5a526f0e1525f524f523f522f18532f531f1c6fe521f8c8fec5fe05fec7fe8c5fe52bf80e5a112e5ac6fec7fe52af528f82b44d141d0e5ac8fe2b5a5a448d8d2b1e3ddd0030e032b15a32bdd44d2b348d4430342b5a12b315a2b8525f4432b4418d1d193fdd5a82b44d144d5a44521f2b5a5a44b4fe88dd0e81668851ff86632e0308d44d03451df2dff51cf1cffe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := dS 742 [0x3825842a7074838239570738239508707382391817073823958170723951efd06239512a70748385b54707385b5408707385b1841707385b58417075b5412a70748388c54707388c5408707388c1841707388c58417073823d517068c3b5417078c395170648382318477993823410726dd358410723b35847074823935707239350870723931817072393581707485b3547075b354087075b318417075b35841707228589d106a6d22841f86228f3d41f86228f3d41f8772285408f8770b22840870722851908107f1d228519162285191f862285191f80722851908707e822841f86e8228191062281841f862281841f87722818191062281819170799228410699228417076822841707f1ddb228416db22841f86db228408707db22819106228f0d4170722830d41f8622830d19106a822841f86a8228408707a82281910622898417072285c41062285841f862285819106f4d228410614d22854080714d2281841072285408a8d072285e43f1062281841a8d07992283410726dd285416382285408773822818417723928517075b2854170714d2354080714d2318410714d3825410799b5d234107992b7d3410799ba234107240e3184107599923410723d6d4170759c8234707593825847075923951707595b54170723584dc70797d318417073ad23417079923416a0787d318417079928934107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1355 500 [0xea4fe20a564f800fe86ffe284fe56ff563f1e0a330a0a0e5daa3a30e3a0e33a3a03feead0cfe33a70fe56ef67fe6dfea3fed6afea5fe286ffe256df3ad3a70fe56cf56bf566f56af565fd2569f564f82568f567f563fdd335d0e5d3a300e3d322dd335d0e5d3a6e3562f72fe561f55ffda1fe560f7c2bba0c7a84a383f561f73fe6aa2fe82fedd2a4fe0a00fe00fe0a74fe8200fef5fe00fe0c76fe55ff73fea3fe82feda5fe4a74fe14af4fe76fe0eac233aaaa1e8b0e8a28a0e2559f2e22e8a2f0f228a8a55ef55bf379f6678fe9a377f9ffe9a88a2b2b3e63a3a8bd3e08b55df88a6ca1e8b1e28a2882e8a8bc2e2559f2e20ebc2eff22bcbc55df55bf2376f1e8558f0e8a88663b3b8ad8a55af8aca2e8aa1fe8a548f8a2eef8a8a8b8b0e8ad8ad8ad375f7a9ad9ad374f9a001e8a3a0e8a1e00e2ac8a373f1e8557f82b2b8a28ad8a7a372f2202e2008a8a001e53e01e27a7dfe9ffe1e8555f82b87a2d9d7a25370f22001e51e036ff6c02202e2008a8a2b8a8a2b8a8a9982e036ef8022fafa36df3b36cf3b23b7cfe662b2b33aaaa7a23b6d7a7efea1fe2b2b3a33b3b3330fe0aa2fea3fe0a8d23afe0a2a4fea5fe3b2dd923a3a0cfe34bfe2dd3a4bfe363f362ffa361f2c3b360f135ff54bf6bea4a91bea235ef35df54cf4ab0fef5fef4fe4a92d0cfe377fe0e3ad77fe3a3ad2b35af1d4b8359f4a0bcf20bcf54af8a,0x88390f56ff56df572f67fe0a566f36dfea2fe0a565fdd200fe0a6af]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 := dS 740 [0x23f0d41f864823f0d470723f0d40870723f0d191069923f0d410724e23f0d1707ae2f3f0d417072330d19081073bd2341f863bd2319106423f234106a8234101d07bba8234707bba82340807bba8234107a9a82319107a8231908107f1da82319107a823191f807a8231908707f1d23984177239841f86239841f877a92398417723984087623984087072398408177239819106239819170703e23417074823984707b4d23981707c9d3984170739863d41707235c408107b2e2341062327d41062327d5c410777e25c410625c87e4106235c41f807235c408707235c191062327d41707235889d10623603f410623585a70661d3584706bb23584707235819081072358191f80723581908707c82341f86c82341f877c82340876c823408177c82319106c823191707f4d2340810723fed4106f4d2341f807f4d2340870723fed417074838254f8774838255a70748382a1d4707483861d5470748384c547070b3824087074838254087748382519107382519081073825191f80748382519707382519087074838218476483821841773821819106382181917079938241069938241707683824170748db3824707db382408707382f0d4170738230d1910648a83824707a838240870738298417638298417073825c41063825819106382581917073826dd5841073825841efd073823b584707]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1395 624 [0x8f592f3bdf2a595f3bcfd04fe5dd04fe591f7a7a58ff04fe5a5a1104fe04fe57fe04fe88fe58df58bf0e7a80fe9ffe59fed2a594f5a5afedd881140fe7c2a2a8855555f115b5bddd5b590f587f5ec2ad3b8f27a31fe38fe04fe12a2d2a28a8d0c3b6f2d205fe8d3b6f2d2d251ceb3b4f2255221c2e29a4e29a2f5f2258124a2b53b3f14221e6c553b2f6c5d1e5d4a4a880e58553b1f850e22b3b0f3aff5587f0e82b581e4ec849ad7a3aef2242e2442240e20e40e8a0e82b2b81e45ffe80e405fe05fe0e82b2b81e45ffe14586f3acf2b585f17c584f17c2b583f1a0e8a2f4f1e20e8a584f3abfd9a8a583f5a5a8a8a5dfe8a89fe1e8a9a2a585f5a5efe8ad4e8a10e8addba9b813a8feb1c10e2eb2e21e1222b3a7f2eb13a6f8a2189beb3a5f8a3a4f580f63fe8a8a31fe3a3f7a57ff63fe05fe57efdd39ff80fe9a8a2bfe57df0e8a558a58a2b57cfca3ca8a57cf57bf578f2e8a2afe7b8a8a62fe8a8afe8a8a0a0a572f8a56ef56cf8a8ad8a8a31fedd8a57df57af8a8a2afe68fe5d688576f0e8a0e680a0ad8a577f8acad8ad0e8a2f1f8aa1fe571f3e8add8ad39bf7a9adbdfe59a8a399f575f8398f8a2d8a88a7a397f8a8a88552b2e57a7afe31fe7a6efe80fe0e49fe53e87a55231fe8a849fe0e5880e5394f0e86e527a7a2dd987a2393f22885855392f852b4e58a8a81e8a0e88a8a981a982b98884fe8391f2567f,0xc2e21e6b228a575f3c6f18a8a3c5f881140fe8a88a8557f115b5b59af7c6b5b5b0cd2d8a8a0c3c4f2eb3c4f17c551e258b556b50c0e5acac55251c0e5dffe599f9a1c3c1f598f43c0f597f8a43bff596ffa51c9b595f2b5140fe594f7c12b2b593f2b2b51590f2b592f587f1bb591f2a593f3bef204fe57a2178f4e212178f2f7f227a04fe17]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 := dS 751 [0xf83c72f5d541f86251e5408707253e5408707bb0b234707bb0b234080723c3d4080623c3d408707bb23b9470742d234080642d234087072b9e354080724fd350870767d3540870772d23b94707215d3b9470781e235408076923b94707244d5408707275d540870783d23b947070fd235408072355a0870761d35408707bb482354087480b2340877bb0b23410723c3d4081074823b94087742d234081072e6d5191062f5d5191060b23190810723b919081072de2f519106204e519106a6d23191f80723f3d191f80723519101d070b23190870723b9190870748e8234f87748e8235a70748e861d3470748e84c3470748e8234087748e82319107e8231908107e823191f80748e82319707e823190870723aed191062343d191062343d191707231889d1064823184f8774823185a7074861d3184707484c318470723185a170761d318417074823184087748231819107231819081072318191f807482318197072318190870748992340648992341079923408069923408107c03f992341077ad9923106992b03f34107563f992341079923903f4107862f99234107992341f807489923470799234087079923191067ad9923170795d68234107682341f807486823470768234087076823191066823191707235cd41707f1d48db2346db234101d07bbdb2340807bbdb234107a9db2319107db231908107f1d23f0d416,0xa6d2341]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1436 424 [0x2d221e45baf3f8f2b3f7f3f6f598f5b3f3f5f597f8a9a5b2f9a9add9a9a3f4f9a301f9a5b0f5a3f3f586f3f2fd8a5b1f8a8a5b8f5b7f8a8a3f1f8a300f8ad5a8a8a5aff5a3f0f3effaffeaffed3ecfdacfe5b6f3ebfd3eaf85fe7a5b5fde5fe2be6fe2fcf5b4f1d2fbf8a2b4efe05fe2b4efe5b3f3e1f5b3f5cfe5b2f8ad3dff596ffa59bd1e5a3def5b1f5bfe04fed5a3dcf7aeb1c662b2b33aaaa664433aaaa594f8a7c585f59df1662b2b33aaaa662b2b33aaaa8b6b6b5155ef17ccabb591fd583fd1a8a3dbf8a8a65fe0e8a65fe05fed634fe2e8a18a8a7c18b6b10e8a11e8a56b0c0c58b55111e8a81e8a80e5b88ec2259ff2e2baba5a2f3d6f5acf580f64fe8a8a57ff64fe05fe57efd18a5abf8a8a60fe05fe60fe58fe28fe04fe59ef57df3b3b7c0c59df17c16b55df5a1f57cfca65a0fca8a8a57bf8a562f0e8a549f8a2faf8a1b1f8a5a7f8a58fed8a7a7a58fe57af7ad7c7a7a8a58fe0e8a2f9f8a5a6fd7aeb1cdd5aebdd579f55cf0c0c048f048f7c9b7c7cd7c9b6b10ffd6b8b7cd5a2f8a55bf3d0f2eb1c8ad8a5a1f578f3cff8a8a5a0f3cefdd577f55af79fe79fe0c17c40fe79fe79fe7c7c9bd9a9a22559f221c7a22a59ef3ccf7a2a59df54fe04fedd576f558fbaba0c17c7cba9b59cf9ad5a5a3caf0e44e8a4ab3c9feb1c43c8f8a43c7ffa3a1c9b2b3a1048f7c159bf8a6b6b1e8a50e8a11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 := dS 718 [0x88fa541068878fa5410788e878284107887828184107789c54106880931810688093581068809285106880979351078878e1d54107889a541041d7889a09510638783a541073a793541073a3541041d73a09351063a9a541063a7b54106883a318410788687823407782380d410788c8782340788279318417889a218410788e1d2541076823419b072398419b6c823419b622ed79e410678235849b0788c823419b788b2e234107235c419b073a35419b073a35410b6d745d6823410723613f4106231879d106235879d106228579d10629c05d41063a305d410623d3d4101d0788308d223f41072308d80d410729cd3d41068878308d41073a3d3d41062308d419b62308d41b6d6682ea4106c82ea410612e218410612e2584106782ea540807782ea184107782ea584062ea54101d0788682ea41072ea80d410688c82ea41072ea5c41068878ea1841073aea5410622ed05d41064cca541062c53f54106682ca4106c82ca4106a9233d5416233d540816233d184106233d584106c1d233d510626be54106782ca540807782ca1841072ca54101d0788682ca41072ca80d410688c82ca41072ca5c41068878ca1841073aca54106233d5419b6233d541b6d678ca5410b6d7233d05d410645d23f3d470748a6d234f8774823f3d4f87723ac5a70661d3ac47064813d3570658e234101d07113f23541f87]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1470 632 [0x66003002e3d035a305d0f35cef5a307fe5a44d03e43b4fe3d5a32b15a5a32b07fe5a44301e407fe5a44d2b4407fe5a4430445ad5c2f5bef5ccf5caf51df5cbf6815c9f85c8f5c4f51cfd40ff4ad24ad40ef2dfa2efe40df2fa3a0a27aea4b111c7a212e203fe1e23e1229a0e25c8fbffe9a40cf1e260e24b2e23e622d041ff7abffe24a41ef257a25eb52b41df15a32b15a32b5c7f4b4bea8a2242e24411d2e2112242e21e42b1eac21e3662b2b32b2b0e341cf3315a4432b449a9a41bf60e4a1661662b2b32b2b0e3419f3365c6f1d4432b443e21e12211616611225c5f4b4b40bf1e208fe0e25c4fc0fe18fe40af22fa1e2622d0e21e63e21e8773e217ff6a17ff20a81fa8d17ff80580e10e4fafa1e4fa2418f417fead114b26611416f208fec0fe4a208fe220e82b551e4415f1465c2f1d4432b4422fafa3e34a4a44222e40e2442c2c444a4aea5c1feaea1a5f409f1e4a9c4a0e9c408f4a4a11222b2b662b0e62b60200e25e06260e2d2e21e62200e202e21e066003002e36644331e46cfe340186f6a185f4a6612efe4a14a2b414f413f4bd110e9f0e9f665bff0e1412f0e10e9f411f4a9c259c4a4a4452b551e4410f146d5bef1d4432b442b1eac23e32b2b662b2b1e32b6a2b20eac21e3406f7a8a405f8a5a2f404f40e8a42e8a1e466fe6c0e405fe05fe42e05fe1e466fe6c0e45aef5adf44582f044ab4e43f9feb,0x8d8d3b4fe3a3e3b4fe5cff65d4fc5fe65d3fc7fedd1e05d1f32e060e5a660e5a2e6d5a0e805a5a4453ff5a0e4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 := dS 733 [0x778e3d254080778e3d21841079a27918416e1d27954169a254e0d069a2184141d6a89a241041d7e1d254141d6e89a0921069a09218106a89a0921069a09258106e1d0925106e3d09251062c13f541066827b4106c827b4106254d184106254d584106c1d254d510648e87827b407487827b184077827b984107c87827b410748f2d7825407f2d782540807f2d782184107f2d78258410778254d54080778254d184107254d5cee1062797b1841627954d541627b540841d627b184141d6a827b41041d7254d54141d60927b181060927b5810609254d5106237b540841d7237b184141d79a27b5408079a27b18410725ce54106d8e23408107235cd4081070b234101d0788e84c34107884c318410788486823407886823408078842d234107482380d41072380d4081072380d412fe07b13f2380d41072a13f380d4107a9882398417882398408178839863d410788c82340817882327d410788384c541078848382184178868382410738280d41064849d25410749d2540810749d218410649d25841068868228410722880d41068822898410729c5408107e829c410629c184106a829c410629c5841062289c184107228380d4107239c184107885968234078823d6d4107592380d410788b0d318410788682893407289380d410788da23184178878380d41078878398410788c87834107883878184107883878584107,0x78e1d218410778e1d25841]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1495 532 [0xcb5e6fcb2cb0a4c21b1b94c5a1e20e6b22521e3a8c8c0a2e5a332e0a3e5a0e6b0a0a5a5fa52fad1e0a5cb3a3a0a0e3a07fe1e58b0e5a51b4e5a90e1b41e50d54554d3e5a0e05e6f05a5a1b1b5d5d0f0e3a00e3a1b1b3e03a0e022002c0e04a5aea5e5f1a1f444f4a1e5a2e4a09fe443f0e5a522fc0e2d2e2fc2fc442f220220fafa1e0fcfc005e341fe4c5a84a5e3f800fefa5a5e2f09fe241fe0a4c30ad24c800fe0a800fecb4c4c24c5e1ffcfa4cfcfc003e31e5a56b226b6b3e022334c5a4c0e5a4c4cabab0e4c2e5a4c4c6b6b5a5a5004a5d1e4c003a2e080e5a85e1f1e5a77d5a0e8043e5a0e48d0034e0336644661e4440f6443ff7aeb1c7a1ceb43ef43df599f9a6564a5dff43af224a8a7aa8fe24a8a438f5c3f5c0f5aeb7a5def617a17a1ceb165a5a19a437f1ffe01fe8596f7bfe04fe599f24a880e4aa0fe8a8a24a433f4a0e9a24a3d3a5dff75fe8bc25def25ddfd430f8ea5dcf8ad6887a7a0e60e85ddf80a08fe808fe808fed0e08fed08fe60a66fafa08fe08fe1e8771e08fe42ff4b5dbf8a1e67a7a881e6842ef27a27afa5daf89c242df885d4f0e842cf880e9c81e9cd0e9c1e65d3f69c9c42bf669c9c82b2b0e842af88d82b89c9c02e9c1e0429f6c0427f81fa425f424f128fea423f2eafa0eea15d9f6dfa5d8f422fea10ff5d7f6d421f4adfa4a65bff5cdf88532f5d2f531f65d6fc6fe85d5f5c8fe,0xd21b1b0a20a2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 := dS 729 [0x784922854087784922818417492cb54107682793416682793410727939841638279184162792818416a9f2d2795417f2d27918416a9e3d2795417e3d27918416fbe3d25410778279398417387827954087387827918417782792854087782792818417487827931847f2d7827954087f2d7827918417fa2795410778e3d2795408778e3d2791841778e3d83d25407279cb541077823dde41077823984141d7ead2318106ead2358106ead2285106092e6d5106092f5d510648e80923107092343d10648092318107680923106092398106c8092310648380925107380925081073809218106380925810609228508107e8092281060922818106a80922810609228581064b092851060928f951061cd0923581070929d2f510648e87809230748780923180778092398107c8780923107483878092507387809250807387809218107387809258107fa0925106780922850807780922818107092cb5106e8092793107092793181609279318107a8092793107092793581073809279510709279285107f2d092795107e3d0927951071cd0927935170927935160e7092318141d6a809231041d7092f6e51069a255a106ec2f254106699a54106689a24106c89a241069a254b2d061b2f254106e1d2184106e1d2584106e1dd13f2510648e8789a240748789a218407789a2984107c8789a241074878e1d2540778e1d2540807,0xda782358407487849231847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1515 611 [0x8ff449f2e2dd22eafeeafe0e2eafe448f0a2e24c155f2fb6fe24a7a3bbefe7b5f1f7b3b2defee2fe5f0f7b2f8fe3b41fe664cbefe41fe5eff18ff4cdefedd0a3a8c2ce2fe5eefeafe0af8fe0add002c8c5a5edf2a24a1525ecf2a5e9f5e3f25a5a0e25b5bbaba2242e2440eac2e2aaaa07fe0e5a335a5aaaaa664431e04aaaab7fe0b0c111e0b5a5a0e0b3e5a5b5b5fdf5fbfb8fe5a0c0c103fd5a5faf5f9f5a5ababa0c8e5a1e85f8f0e8d7fe0e0cd5b5b5a5a0b0b5d2fd0fe5f7f3e0b10b0b5fbfb9fe0b53db50b52fe33ad688d0b855fe0b0b0e680a0a0b0b0e8bafe2e0b80b0b0e80b53fe300e80e8b2e0b80b0bd0b1b1b0e6bbfe1b1b660b0b3b3b84e0d808800b0b00b0b00b0b000b0e099660033e031b1b1e030e05533aaaa33d660032e0aaaab7fe5f6f6b8fe5a85f2f5ecf5e8f8d7fe5b5a5e7f5e2fd0feba5f6fb9fe0e1b52fe1bd5f1f1b55fe3b81bbafe985f5f1e1b5d30e3a00e3a35f4f53fe5f0f1b1b5f3fbbfe3b0d8bd0034e058b1e5a6b5eff5eef1e5a6b6b5f1f5f0f81b50d5a80d03d30d00d3a31afe5a0e60e5a661e5a3b3b150d1d660032e0aaaa221e42250e5a3a3a8c8c25a5a0e23e3225caf5a4b447f5ebf4b1e25a218fe446f1e2fa0e2440a0a1e40a0a34cbcb5cb33a338c8c3a321b22d22991b3e20e9445f5e292293a3aaaaa333a3aaaaa5eaf0a5a525e9f5e8f94a5a5e7f18fe4a5eaf2e0a,0x5a087bbc7b608fbc7b6bc2607fbcdd3fc22604f602f5ccf5a1a0f44df1e2606f605f2ea4b25a22b6fe11b6feb6fe0e03fe1e2b6fe44cf11d220e7b227b44bf3e2d227b7b4e27bfbfe223b3b20d1e24c221]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 := dS 746 [0x239840867823984080748782398407b4d782398107a9d23984107239854e41077823585a06c878234086483878255a074838782a1d4070b387824080769387854080738785408e907483878254087483878218464838782184176838782410748a838782407a83878240807387829841638782984107387823b58407387825842a07483878239507387823950807387823918107387823958107aa3878510678239512a0738d9e258410748fa2540648fa254107fa2540806fa25408107e8fa24106fa2184106a8fa24106fa2584106faabe251064878fa2540778fa254080778fa218410778fa258410738fa2584107fa239510648387823184748782393507782393508077823931810778239358107aa7835106fa235841070b782284080769782854080778285408e9076978285410768782284107a87822840807782289841074b78285408074b78281841077828f95408077828f9184107a4e228540807a4e2281841072286b2f5106482cb54062cb5408062cb5408107e82cb41062cb184106a82cb41062cb584106f2d2cb54107228cb540807228cb184107782cb540807782cb184107387822854087387822818417782392851074b7835408074b78318410723cb54080723cb184107382cb541077823d6d410759c87823407593878258407597823951077823584dc073ad78234107c8782893407387828958407,0x7823185a1074868782340778]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1545 619 [0x5627f3bfe7a7a626f86fe3bfe0b849fe8554e850e95525d3e503fe52625f552dd27a7a2892624f22631f2636f635f0a634f0a0aa7fe0ad633f20a0a00fea9fe20a632f800fe631f2621fdd5d5d33fafe33630f33620f3a338bf3a0e3dd330cfe81ecb62af0ecb1b1bcbcb97fe1bcbcbd97fe629f627fcbccfe3cbcb50a97fe0a0adcbdd0a1b0a0ad626fcb5cbcbfe33acbcb80e5cb551ecb5d0ad1ecbdcb1b0a5d6fcafe0a1b3e0add82e5fa0e5dd0e5cb0e51ecb5cb5d5fc3fecb450f1ecb623fcb03fe03fe1e0a5d33a33620f3a1e0a3a2e33a622f1b0accfebefe1b1b0acbfeddefe1b1b0acafe25f5fcbc3fe28cb621fcb1e0a5d33ad1e3aa3a2e33a3361ff0a61ff61efa7fe61df6ada9fe61cf20a0a00fe0a00fee3fe61bf200fe0c00fedd1d1d3afafe60af3a6a0e3a6a6a37ef3a6a0cbafa7a7a618fa6fed323a605f7a5f9f4b4b617f7a616fa6fed527a5f8f9fa615f26fa21bfafa4c4c2663b4c660033aaaa4c4c004c4e01efcd09fe614ffcfc608ffc44ff0616f09fe8b1e09fe0e8b0e09fe8b3e09fed09fe09fefcfc613f0efc607ffc44ef0d50e8bd8b08b3e09fe009fe09fe0e009fe09fe1e009fe0dd2cd5cf2fe23bf1fee2fefcfc5f4ffcf8fefc5f3ffcfa3f2fea7fe80a0af1fea9fe20add3adaa60cf30cfe26faf2fe5af1fe5afadd2cd5c3b2c21b1b9faea4a609fe3fedd30cfe3d04aabfe84b4b0e4a,0xbd4a3b0c3b24a4a2a5fdf2a24a63ef167f5a15a5a167f83fe5a5a12e5a63cf5a5a04fe5a86fea6fe7a7a13bfe7a5ad0b84a2a24ad0c2a5a54a7a0c5bfa4ad5b7a10c5b639f0b0b8003e80e40c0c1e45a5a0b56fe3e5a8a5a0b0b7a7a63afd1b0b3bfe62ff7a7a62ef86fe62df62cf0b97fe60e0b81fe5f6f0e0bbc2afe636f0b0a41fe62af622f0ad0b0b3bfe660b2afe5fbf3b2629f56606f2a5faf2aea628f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 := dS 737 [0xd1810623d9d58106382e2d184107382e2d58410768bed23410768a72f234107380a2984160a239512a070a8c39510624d23984107a83824d2410768234132d0723984132d07a83824132d072c23f54106388c54132d07823f254106270ecae4106686c231066c2398106a86c2281064b6c2851066c28f9510699d6c231810799d6c235810799d6c2285107f5e6c2510699df5e6c2510799d6c351523f076c2318186e07680a6c231076c270e510623984e0d523984e0d16b0d354b2d064868492346486849234176865e234107682e72f34107684923984174939863d41668492284164922898416eb49228184174922818417a7a6e228541074b4928184164b495417a074928f918416492873df95107eb49f95410749228f91841768492283417492318417a7a6e2354107623f0ae235417680a4923417fb2398416fb23984107d6e254106fbd6e254107a8fb22841074bfb2854107fb28f95410720bd541062280bd54107fb20bd54107fb3f954107fbe1d254107fb254d54107fb49228184174920bd54107d4e2341c0d07682341c0d0723f0d41c0d07239841c0d07d4e49234107492281841c0d74851d7835067823ac5a0651d7835106aa2f25410672d7823b9407697844d540807697875d540807690fd3540807697823b940778244d54080778275d540807782355a08076948783540748e878235a07487823185a07,0x6823e2d4107c823e2d410723d9d50810723d9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1600 478 [0x5aba657f45bfba655f45af9654f99d654f6d69babadd0e8998443b1b1b98459fdbaea4b228822652f2651f282a20e93e27a6e23a3a30cfe66522e33a3a60e33a2c2c2652f7a1dea4b17a4a4aeb4a651f4afa1ffe5d21e61ffe08fe1e62c2e61e02c2c2240e21e41e2ababa1e22a2112a281e2110c11e5b1eac993e20230e0332322023000e233aaaa334a3b24a3b6b24a2a40d300eac21eaa1e2303303d2ba224433aaaa1e11e7a80e1be809ee13e7a810e85a555e1440a0a440a0a41e0a31e42a457f7a4e27a7a5a5a7ad4b4bea7a5a5a1c182114a4a2d0e22a456f64bf649f2a2aea44fe2e7a0e2771e2647f22a2e27a7a71fed7a64af0afe4cd1e264af65e263b3b22dd221bfe1bfe648f221bfe0e261bfe1bfe0e20a2daa31bfe61bfe455f60aeaea3b0afe2c03eb85e15a5a7ffe5a03fe03fe55a114a8647f4a7afa4a1e0a2b2b338c8c2cfa7ffed8c8c1efc7ffe09fe0efc454f8c8c3a3328c4c2646f2d3eb2207feeb87a22eb282645f1d7a641f640f63bf6c446c6c403f46c642f2e43e0b6c7e4642f163ff44301e46a6a3fbf46a50e5a33a338c8cd643f5b4fd6a0175f6a0b0d6ad0b63afd0b0b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 := dS 730 [0x23540804d0723184104d072358404d0611e23541076823f9410771d231841072373d5081072373d181062373d5810671d38254107382bcd5410723bf954107239f951065bf95410668ba2284107ba218417a07ba2f9184107682326d41076831d234107c831d23410731df95410668293d34107c8293d34107293d28184107259d3508107259d318106259d358106259d285106bfe23d6d410723d6da23f410759683824107382d6d41065923918106592395810659aa25106595b258410759c8ba241075931d2184107682341dc07c82341dc623951dc06226d541dc631d2541dc076897d234107c897d234107682b0d34107c82b0d34107382b0d184107382b0d5841072b0d3b541072b0d3951065bb0d54106ba2b0d18410731db0d54106a922fd3541722fd3184168ad235081078ad23181068ad23581062321e417ed0768234140d07c8234140d63ad228410668228416a07eb254140d0768c5d234107c8c5d234107c5d2281841072ad235081072ad23181062ad23581062ad22851066887d234107c887d23410768382894107c8289416a0709d218410609d25841062b72f541069c2f09d254107e2e09d254107c5d28918410768da2341668da234107da254140d6da218416a6dac5d254107e2e254106269d318106269d358106da269d318161ceda23510738da21841668d5d234107c8d5d23410723d23f54107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1624 710 [0xcf5da6a46dadda66dadababadda0e72b2b744662b2b30e2baaaa12afea1b991beafa66dffa4b4a21b0e9227a291b2e20a22d0e266cf0a299224a0e23b3b2669f2203fe2e3fef5fe66bf8bfe220e03fe222a2a2668f7d7d60af0e366af0bfe30e0bfe33667f30bfe33f4fe8bfe5666fcb4a65df546af665f2efe27a4b7afafa1c7a1e4a24a2609f54cf18fe469f4a5e20a3a2e0a920a0a3a0ad0a221e03a468f3a4b18fe4a7a664fea4b663f4b4b18fe661f18fe18fe20a60a669f0a0acb89668fcb666f30a39d9d220e33a0e33a33ad1e3aaaa0a0a5d2233e3a34a92efe665f5d2e432d1e4a24a4e26b6b0e4a0e29660fab6a499d660f0e66b0cd0e9badd0e8998448499442ba812467f0e2ea7a221c0efe1e4a20e0efe466f4a2e22e84a4b465ffafa7a7a222c8c65ffba5a65efba4a8663b85daab6a46dadda0e66bdadababadda0e70074470e4660032e0aaaa24cfe7afa265dffafa91e5a99463f22d5afafa4422fafa220220e05afa223aa3465cf885a5a5d8f5a4b462f4b1e0f65af4b4cfe4b1e5a24cfe4b7a65bfba7afa0eac2036f461f33220e3fafa4a5a5a4a4a965cf4a9460f0e4a9fafad330eac2036f45ff3e24a0a4a4ad4a4a990e24a0a0a0e24a4a0a24a114a4a81e24a4a2e824a11d20a4a220e0a4a659f0a20a20e0a90e0a220ad0bfe30bfe0a0aaaaad220a0a1b20a2e20a0e20afafa45df4b45cf4a21b,0x16fe479fba0c146f16fe16fefa478f4416fe16fe0e82b2b81e4477f14476f26aeb1c2c8cea674f5a4b673f4b475f4bd474feb11fa913fe99d0e13fe69baba13fe13fe0e899880e4473f671f670f7afa8c2c3d1b3dcdc9dc33d3a3a30e3a33a333aaa0e3472f33132f132f5132f33d1e3a33a0e3472f0e33a3a3fa4a471f6627aea7a470fea46ff4a66440e3a340e3fafa43ba66ff46efba66ef46df883b6846]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 := dS 734 [0x3412a07482393181668239310648aa235107aa23508107aa2318106aa2358106485b2318417685b2341074817d23540723540818d0723184118d076828c34107223d3508107223d318106223d35810651d2285106228a1d5a10613d228510622855a0816239d5410622839d54107239d5408107228521d106228521d08107303f6822841076822871e410768d2d2284107a9d682284107682a2d284107ebd682284107a82285a1062289840816b4d22898106c9d2289841072289863d410768eb2284107eb24fd285107eb67d28541072cbd285408072cbd281841072f23f28510629d228410629d228417a0768228417a07eb254087a07eb218417a07c4e228540807c4e228184107b23f2285106684b22841074b254087a074b218417a07228bbd540807228bbd184107228bbd58406228540804d0722851e2f106228184104d0722858404d0611e2285410768228f941072288bf91841771d228184107228bcd18410722873d50810722873d1810622873d58106e23f22873d510722873df91810722873d8b5107eb2f9540807eb2f918410733ef954106a0e68228410768228a1e4107682371e410768382284162392850816239281815aa22851065b2285408175b2281841617d22854107223d28510629d23417a076823417a07382540817a738218417a623b5417a07239517a065b25417a07684b23410723bbd58406,0x4cd6838241076855e234107682]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1653 712 [0xacac0e01e20e2a8e2a6fe9ffe822a99fe2a2992a28292a21e9d498f827a90b7a9498f899d8822040f040f133f133f496f133f23b6133f495f662b2b30e2baaaaabfeabfe4b4babfe4babfe64cf4b494ffafa7a7a67af7afdfe22fa4c2663b4c660032e0aaaa64bf493f7aea2492f4c64af491f0afe4c37fe4c4c37fe24c4c2e37fe037fe37fe1e037fe0e016fe16fe48ff662b2b33aaaa16fe23b6d16fe16fefa48ef1e016fe16fe016fe16fe016fe16fe1e048df6c048cf27a7afa38c7a44fe685f683f4b682f649f48bf4b1bfe680f6648af22d489f7ad6fad913fe99d13fe6613fe13fe69663b3b13fe13fe913fe13fe90e13fe0990daa06680f9648f99d32488f71fe487f1e60e033a000e3fafa03267ff7a4bfdfe4b43fef3fe4bea4b4b7a7a67bfea7a7a4bd2aacac222a2a1e2678f0e22c0e26ca7fea2fe67df3ffed2e2a990a677f2e90a00fe0a00fe0a2e92e0aa9fe6a4fe60e2a60e90a0ae4fe663dfe0a3cd3c3cd3c773c30bfe0bfe676ffafe4e3ea3aa3fe3a2b3ffedeaea0a0a675f6a5fe661e0a3dfe0a0aeaea3b3b223a3aa8c2c0a0a000a0e00a0aaaaa67af4bebfdfe7a20a0efe678ffafad0efe0afe0afed0efe0efe99b1fe1e0afe677f90e0afefafa675f0afe1b7f20efe0efe0e040f0e0efed990efe0efed0efe990efe90efe0cfe0cfe3a3ad47bf3ad3a3a47bf47af7a37fe5a0e801e5a115a5a11,0x1fe01fe7a4a7a7afa692f1e24a223b3b61ff561f24a690f9afe3b22991e292e2d2a2eaeaf3fe2aea66dfea2aea1fafea68ff4a1f0e01fe2a2eaeadea690f61ef3c13a0bfe6a3a6a1f6f13c67df0bfe361dfd3c11d0e3ce4fe3c766cf761cf13c3c1e15b5b1e13c3c10e3c66bf73c761bf6e155ff4a5a9afe3b10a67bfeaba4a1f7a15a2bba0c146febba68ef7a5daab6a46dadda0e60a66bbaba14cfda0e70074470e40066003002e300e20220e0660032e0aaaa0200e25e09c9c59c330e3a33a0e349ef0e33a3a3aa349df33a359c261af3a349cf660033aaaa88a267ff49bf4bd1ffe19fe19fed4b4bd7ad4bd49af0b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 := dS 733 [0x816231be408107235821d106235821d0810749e2340810769c82340817c8234081e974851d38251070cd254106483813d25107480cd2541073824c55a1074d2f25408107382521d0810748382185a16483861d218417483824c1841748683824166838d2d24107a9d68382410768382a2d4107ebd683824107b62f683824107683855e241076838298416b4d382981538bed2984163829863d41648382984163829840816b4d382981063829863d4107483823b1846483823b18417683823b41074838277d540738277d54080738277d18410738277d584107483821842a64838218412a7f7e382410668382412a074838d0d2540738d0d254080738d0d218410738d0d258410738d0d21ad410723b58412a07d0d23b5410748382391816683823910648aa3825107aa382508107aa38218106aa382581064823952a0648239512a072395082a0623950812a072391812a062391ad12a062395812a06d0d2395106d0d239512a07aa2512a0648385b21841768385b24107483817d254073817d25408073817d21841073817d2584107483825418d07382540818d07382184118d07382584118d075b258412a07d0d5b5410617d25412a07483828c18417683828c41074838223d510738223d50810738223d1810638223d5810628c3b5841074828c39510728c3950810728c391810628c39581064868382341768382add4107,0x51d2358106cb2f23dbd410723dbd5a10613d235810623dbd40]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1683 901 [0xa7a4b7ad6a7f03fefa6aff0a6a6f1e0a6a5f0a0ad0a2660a6a4f0a0a19ef8cb6a3f697fcb0a80a6a2f0a0a03fe03fefa0a32c6aef2e2636f572f6abf9bfe226a9f6a8f23b22694f3b2203fe03fe1e292e2d2a26aaf4a9ff3fe2aeaea6a7f2aeaea693f0e01fe2a20eead6abf635f6a1f3c3c533a0bfe33d53c634f67df6a0f366af3bd0e3cd3c633f63c3ce4fe67769ff0e60a60e3c0e60e3b63c3c77632f73c7769df3c3c6e72a2a770a0e26a9f220a26a6f0a6a1f0a220a0e20e0a220a26a8fac2aaeaea03fe30cfe220a20e0a0e20a0a6a5f0a6a0f0a2201feac203feea91e0ad0ad0a0aeaea0aea0a0adea1e0aeaea6a4f0a69ff2e0aeaea0a0a0e03feea1e0a6a2f0a69ef0a1e153f00fe00fe153fea6e00fe6a3f84fe631f56ff69df95fedd5d5d33a33a69cf30e3a23a2e30e3a5d33a69bf30cfe0bfe66afdd0e7d7d7ddd0e3630f2e356ef69af699f3b9bfe0a250a2a4a9f67bfea569af1e0ad2660a20a8cb2cb699f32bd3b6d7a9885697f56dfcb95fe1e0a5d3a3a23a2c2c1e3a332c0a0a3b696f56cf694f50a2a695f693f5696f56bfda530a5da56af33ad0a0adadda60a6569f3b3b1e0a14cfda0e7568fdada7700eda7788567f694f0a3b566fea530cfe3a33a35ea0a33a3b565f33ad0a88d0eea2880a3b0a0a2e6564f660a0a221b4fea8828884feeaea2a0e87288563feaea0e870e2692f4b5a7a4b691ffa,0x9a9a0e700746e17ffe440e240e2440b0b0e80084480e47a7a440e5a4c0f8a8a0e8001e846c3f58a4bff7aeb1c5a4bef8a8a24a8a8a2ad5a4bdf6c0f63bfd9a736c1f3b3bcbcb5cb225e0f0e3a8c8c1e3a6bff582f0b53db6bef581f1bcbcb5226bdf3b3d1b3808fe58a6bcf2e263af580fd9dfe1e20e3b22880e26bdf2257ff7b3b3b9dfe87b3b3bd57efd2d52a2a5dffc2fe2a4b5f6b3f6b0f6aef2a1e7ad2a4b4cfe0e7a4b4fead8501fe19fe19fed2aead2ad4b3f5801fe0b0b01fe01fe7a201fe7a6adf01fe1e7a6b7f2a2a4b1f1e01fe7a7a89987a7a85580e01fefad22a207ee898e8990e25525227a2651f28820e90e2556e257a5d49fe49fe852e849fe0e84e520e5d1e5fa50e27a2e23bfe31fe2a35fe1e27a28820e91e28552e22e2a6e286fe80fe28522a9cfe6e22a2a0e22a222a2a1e22a1e977220e899822dfa1e20a1b0a6b2f0e0a2e20a26b3f20a03fe0afed4cfe7a03fe6b2f1b1bd3b1b1b984acf0a2e26aff0a0a1b0a26a9f0a1e20a0a6e26b1f26b0f20a26a8f0a0a03fe0a0ad0e0a1b0a3e01fe0afa7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 := dS 744 [0x5410698d3541e90798d23541074851de82310748e813d23107e824c35a107e82321d0810751d23181064851d231810713d23181064813d231810724c3185a1076948231841723143f408107231821d106231821d08107923f234081074868235a06486861d23407486824c340768235a1064868235a1076861d2341076824c34107696823408076823408e90748682340866968234107682341e90768af2f2341076823713f4107681ae234107682cce3410768133f23410768033f23410768ede23410768288e341074868d2d2340768d2d234080768482f23410768ffd2410668ffdd2d24107682bfd410668d2d2bfd410748a9d6823407a9dd2d234107682331e10668209e4106682c5e410648682a2d3407682a2d340807682ade34107682fad3106682fada2d3107d2d2a2d3410748ebd6823407ebd2a2d3410712da82341689e23408107a82321d0810723bae4081076923984081723984081e97239841e90768239840862a2d398410723985a10624c3984107a9b4d239816b4d23980816b4d6823106b4d682398107b4d239817ee07d8d2398106a9bed23984172a5e398106a9c9d2398417c9d239840817c9d6823410723987bd40623987bd4107a9239863d417239863d4081723981de41072398d7d1062398d7d63d107682363d4107b4d239863d1075ee29863d41072dce9863d4107a965e239841773e2398106,0x6ed2341e90723b921d081076ed2340810783d3521d1e90798d3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1732 631 [0xb1c0e2a2de9fe220e2a222a22ae9fe2a22ad4a223e2ade8fe2e26bcf2a2a7abae8fe5a7a4bdea4b98feecfe24a8a8a2adeefe98fe22a2dfe1e27a7adebfe17a4bea7a9b9a9adedfe9a14b7a01feea5a4bd4b4b4e8feabad4e7fdba5a4e6f4bbad4e5f4e4f24a4e3f24aea4b11c224b4e0fd4b1e24e2fea4a4aeadeaea1a3f4dff1e4a4e1f4b4a19fe6d7f19fe24a19fe16d4fd5a6baf68cf5a5ababa0c2e5a2201fe4b4b4def1e24a5aea1ffe19bf4ddf4a0e5a2a22a6d6f4dcf2a6d5f4dbf6d2f268af11cdd6b8f689fbaba0c57c7cba9b9efeeb0bd441e7a5a4d1feb1c6d3f8a57a1ceb4d0f5a4afefe7a04fe24a5a04fe12ad5a4cef1210c125fffe0e22a2a4ccf0e7a5a5a6d2fd57a15b0c7a4cbf2a22a0e22a2218220e2a2115125b0c4a222a2a6d1fbcfe4a2a19df2a2a884a2a110c0c2a4e263ef58ff115b5b2a2a6d0f4c8f7e2a6cff4c7f5b5b22a2a6b7f2a5bba2a20e2a8dd11d9a1e7688f1163df116c7f115b5b1e16cdf2a5dd211653f281e20c15b0e15b5b2abcfe80e158df15a2a2a1c2a4c8f5a7aba4c7f7a11d0b810e810e80b0bd82e158cf5a4a7a815a4a8fa4a58cf12a6caf01fe1ffe11515a2a2a22a6c9f4a258bf10e5a7a6b6f7add1e86c8f0b812fe1e8687f0e858af5b5b885b886c6f85a7a5a4bdea4b10e84a225b1d800fe00fe84a5fa899d54a26c4f2a1ffe01fe4add21164ef281e21e15b0e1,0x182500feb6c3f6e0f55a214fff7aeb1c6e8f4a5a5a1e24addac22d4fdf8c2c641f9a16e6f19a3b3b5aef0b10b50b0b14a2d0b8a8a5116e2f0e9a63ff19a9a115b5b1e16e4f6c0f640f9a116e5f3b3b0b0b6e1f0b0e66b112febaba6e3f6bff5adf0b0c1db6bdf23b14a2d98feaafe13b4a7a1ceb8a8a6def8a612fe66baba6e0f58a7ae]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 := dS 513 [0x51d23ac106ec23ac5a1072a33f5410623ac08e106a7e3ac41065fd355a1065fd3ac41065fd23e5410623ac89d10648b813d2350793e255a10651d4c3510613d23ac10693e2ac4106232c2f4106413f35410623ac79d106216eac41064c37e541064812d23eed41712d2355a1612d23a1d41612d23eed416eb2f12d23541712d23433f541712d233f2354172ee12d23541751d2350810713d2350810712d0b23416230ce408167de2350810762e67d350810707e91e3508107207e350810772d24fd510672d67d5410672d67d25410712d2354128d76ae254106dfd23b941072301eb941072367e508107ead23b91069ad2b941066912d235417694c35410769235bd4107694823b9417699ad541066998d354107699ad254107244db9410669244db94107244d5408e0d07275d540813c769275db9410769233d540817275d5408e0d0723521d081a0785e2321d081072374e21d0810735e23408e907235bd41060b2321d08107235bd40810723b921d10623b921d1e907]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 1331) (nx := stop_x_5) (dH stop_P_6 1770 391 [0x9a9a6c2e9a443e6c40e6c0b42240e2442242e21e42242e22e40e240e2444a0e21e42240e2444a0e21e42240e2443a2fafa1e42242e20e41afe40e21e40e246e6f6e5f6c6c6c1f6c0e40e6c46c0b0b42e0b1e4221e42e242242e2442240e21e42242e21e42242e21e42240e21e46f3f2a7a1e42ad1e47a7a0e2a514f0e7a07fe7a07fe2bd19a0642f50bab6a42a513f1e7a4e2a512f11baf6f1f31da6f0f3aaffe6a3a5daab6a45daab6a425a5a2d1b0e23a223a3a25a5a216bfd0e23a223a3a16bf511f1b0e3a07fe7a25a5a2036f510f2250ff5a2ba6eff50ef9d25a5a6e2baba25a5a1ecb50df3e250cf7a07fe2b6eef6a23a50af9a28b5298feaefe17a4a0eac0e4a5aab4aac24a25a4aac24aab16bf505f5a2fa8c3a224b4e2643f5b5f197f504f22508f08fe5b5f8b4a108fed9cd6ecf507f9c52d644f506f6ebf2b2ac19cd8a8a56eaf58a2ad503f3e9a55225a5a55502f9a0e5226d3f8a8a1e5a22501f8a8a6def8e8aba81a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ ((stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)) ++ ((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ stop_d_6_13)))) ++ (((stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16)) ++ ((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20))) ++ ((stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23)) ++ ((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ stop_d_6_27)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)) (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 stop_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16)) (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20))) (LevelN_append (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23)) (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 stop_l_6_27)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 2660 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[1,0,2,3,4,5,12,9,13,7,14,15,11,22,23,19],[20,21,6,8,10,25,17,24,18,27,26,37,30,33,29,16],[31,32,36,34,39,42,41,38,28,43,40,48,47,46,52,45],[35,51,50,44,53,49,54,56,55,64,90,65,58,60,61,73],[67,75,72,82,57,99,115,83,88,128,66,96,86,68,84,122],[148,111,187,123,69,117,201,70,127,157,59,113,106,89,174,121],[87,63,188,97,153,130,155,76,102,180,222,214,110,142,202,208],[197,152,166,114,171,220,258,139,135,71,136,107,252,129,133,196],[91,216,231,205,233,212,147,124,186,168,146,243,192,108,158,223],[234,62,227,118,217,226,259,218,140,154,225,77,280,1296,1647,1544],[1625,1545,1546,1100,1684,1095,163,1094,1911,1877,2912,81,1492,189,1910,2050],[271,119,215,1878,1096,1872,240,1871,1870,2011,1204,1867,1866,265,3010,298],[260,509,1297,2688,134,459,1099,2479,2480,1869,229,552,2115,274,2660,1694],[272,2556,1203,2131,1109,2545,291,203,349,1854,308,356,293,345,1719,289],[551,296,907,1543,1555,1785,2892,1874,191,988,1876,116,2801,2800,2769,310],[1783,2323,739,2324,287,361,2342,103,826,743,742,741,740,1762,165,327],[1852,2597,241,340,1215,392,2450,1106,309,2444,1821,273,322,510,1908,331],[395,311,508,838,837,1235,1862,1255,2055,2461,1631,831,2462,2463,131,2378],[2564,1281,385,2465,1639,839,2470,253,1629,829,1263,766,787,793,466,1608],[248,1113,1278,2366,2362,1743,2365,1881,1780,1280]]
def stop_d_7_0 := dS 777 [0xd5081072365d181062365d581062282b1841072282b5841072288b5410720d22854107228c6d5410722865d5106eb22b54107a92892b5410082892b540810082892b1841072892b5841072898b5410720d28954107da22b5410735d254106a96232b510086232b50810086232b181076232b581076238b510720d6235107623c6d510762282b510762892b5107a43f2354107743f2354107543f23541078a3541e90723541443f07688a234107c88a234107388a2184107388a25841078a25412a078a254140d07a98a25416a0088a2540816a0088a218416a078a258416a07b9d25410623f82f54107993f2354107788a235408008788a2318410082363e541078a23540870088a231841700892e23541078a62350810088a623181078a623581078a63517078a22b540810088a22b1841078a22b5841078a28b5410720d8a2541078cd25410655d2318410755d2358410755d25416a0755d623510755d22b54107343f235410723541243f07ecd23510655decd2351073855d2541074862d23540762d2354080762d2318410762d235841073862d25410762d623510762d22b54107043f2354107c33f235410762d25416a07b33f2354107db2f2354103d00823541a3e0723541a3e03d00848235403d07a92354103d00823540803d07235408103d00823184103d07234ee4103d0723584103d0738254103d076235103d07,0xa92365d51072365d5103c72365]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 449 2503 [0x53e0a003e0acb0cb00fb0fb000a0aea0ea00ca0ca3e020a0a25a0e2d5a5a323d214eaa113eaa16ee52e2b225a212eaa16e51e0a3a0a22333a1e11eaa1e50eaa0a0a921e10e0a3a0a3a0e1aaaa0a0a11e91e1caca110a1e1caca0e20e4000e20e07e2520a6e26ca0e6566cc1d1f21cff68a8a0e6ca2e61c2632e61d4f0e966335a1d0f91cef28a8a60e5a332e62e9663602fe3225a5ad6331d3f0e91e61e40029a9a23e5a5e90e03003229d9d1e128a8a3a3e10e93a0e1eaca11004e1ead3a1ea4d3d443a440e3a53a3a4e548a8a3a55ab3c3c3a5b3e3a0e55b5b3a3a1e52b0d9d0e0dd2e0554e083a0eaa3a99d3a3a00eaea40e24222e4282250055acac6e2ca2250052660e262e3a2663a2b2b3a0eac3a3afbcbcb3aca3e3aea2e3aea3ad4a60e961e4a3e3a4a3a4eaa99eaea2200e20020e02b2b00eac00fbfb00ecb00caeaea1e0ea0e019fe9a22128fe9ca11e0cc8a2ecc0e2cb1e2fb0efa222ecc0505cc1c3f008a1efa2928fe201e200e21e02055e0caca554c9a2228fe9ca11e20a1efa1e20ecc61c55cc1c2f20afa2fa2928fe28a8a0e25e5add2e28fe6d28fe28fe5a1c5f4e5a6302fe0e35a1c1f09a00e23e5a1a28fe0e9003a5e93a6e09a00e25e5ad28fe9028fe028fe1c4f4e928fe28fe5e03a9a3a0e23eaa9d2e99a3a99d5e1aa5e1aa08a0d0d0e3d3c03c00ab0ab0014eaa0e55b00e50e05aaaa0e52baaaa,0x65a5a96a6a892299d6a2e91e0891f0f0905a5a96a6a090d0d5eaa1e9d2e9d909ee11dcf15eaa1e91eea22321e53a0020e54e2003e5bca7e50a0a380a0a006e5ca6003a1e5fbcbcbfb1e5b0e00e5ca51eff277396a1eef4d3d443a8a8a45e5fbcbcb414002e5beaca8e51e8f1ecf37d6a96a1e7f1ebf4ad3d4a4a3a4a0055b3e528a8a3a5e5fbcbcbfb0e5bea00ca0e5ca351feaa3a1e8f53a1d1f1c2f3aaa3aaa33d51fe75a5ada31e7f0e5a351fe51fe2e78a8a31d0f31c1f30e51fe5a5a4e3d51fe0eda40051fe51fe4431e42e31dbf2a2a440030e51fe304e34d0e3d1e43a41e3a03a3a553a3a53a50e3a001e3502e596a2d3a53a1cff3aca1e1f99d2e6a1e3f26a1e2f0e6a0a0a336a6a99891cef3396a6a1e0f6a339d6a992201e6a030e0998903396a6a1dff090970e2d0efa21e00e22e1ca211daf20e11cdf110e21d8f20e1eaeaebd0012e01d9f11ccf02e1ebeb1126e08bfe10070d5eaa1e9d2e9d909ee11d8f2e11eaa1e91eca20a5a233d1e22e981e7980e0a20a21d7f5a28a8a3222e98a220e938a8a3223222e9822335a1dbf983360021d6f5a2abab33e299a220e9300311d81998811987e1d3a3a63a0e1aaaa99eaea773d3a2eaa3a0e53a6e7003aab3c3c3a3a8a6e3a2b2b3a8a8a53a2b77983a3ad73ad3a3a553e3a1e73a5aa0e3a993a3ad3a3aea0e3aea0e70e677661e75600e65acac2e6060eea6ca50,0x50cc5a5ad9c9c8a8a9c9c206f205f9c9c202f9c200f2e9cd3fe9cd8fe9c1eda1bda1b9c9c0e5a35a39c9c0e5a335a5ad9c5a5a02a0204f1e09c9c0abda1e41eda0e0da00e5a35a30e5a335a5adddadadddadad11d001fff1eda1e187fe11fbfda2e1aa87fe0e15b115b110e5bbe1dad0013e4110e05b08e1d8a8a0e0abab00e3c00aa00e52e0aa5002baaaa2bdad0e08a0d0e03c0ab143e10e02e1aa07e15ad0e48a4d1e41e5a144aa334aa10e4aaaa5aa52eaa50eaa5ad0e0d00daa0aa33d0aa10e0aaaa5aa52eaa50eaa221a0e203e3a01e23a00ca3aac3a2b3acb3afb0e0eaca3a3aea00ea1e0a1a3dfe0e0a2e3aca8a0ca3a0063aac3a2b3acb3afb3a3aeaea3a3acaea00ea1e0a4a4a0a0a00e3a00ca8a8acaca003a2bacac3afbcbcb3a3aea3a3a0e0ea00ea3a3a220e1a0e21e3a00220e3a23a223a002e23a3a223a3a0e2cb223a3afb0e1a0e27e3a221f6f2c2c1f5f2c1eaf0e2c1e5f1def9a9a2c62c1c7f4e2c6a2c1e22cd2c6d63dfe1e21f4f40fe1e9f0e21e4f1e21d5f21c6f40fe40feabab0e280e295e20a22d0e2771e21d4f21c5f1e0a1e2881e20a0e20a1e25a2dada1e21d3f21c4f1e5a1e2880e2001e200221e0aeaea0a0a1e01e10a1f4fe010e02e1ebebeaea1e0caca13efa210e25b20e11ddf1e21dcf1e21caf110e2eaea1f3f26a9ca3a0a96a13a1f2f63aca220e90e6ad0e6a7a6adada891f1f6a9,0x75aaaa70eea7aa500577000e705a03006a0877001e7ea4400aa44743e00e80e071e0dfe85a1e86a0e8501fe0e8eaaaeaaabbbb05051c1c87780e5ad1e6a80e7812fe3b12fe3b4e6a0e8224f885a85a2e85a81e781b71b70e6a85a5a77ab3b5a885a00b3f08d1e6a80e5a83b12fe812fe003b2e6a0e8223f6e6a0e85a85a07a081e06a6a080e5a0ab3b5a805a5a899d1e88a0e891fe0e8226f8225f0e5a88224f5a3e89222f5a5a1e897a85ad3fe8899398892e81e40e5a44223f5a3e8445a5a0e81e499392dfe0e2d0efa211d4420e2bfe2e20e1221f2bfe10e211442bfe87feca1ca0e1ebd4a4a12e4a11ebeb1e41129a9a4a0e1aaaa19a9a4a0e92e4a220f4a4aca1caca1ebd0e49a420e1aa414949a18e4ca1ca147481e5ad2e5ad5a01fe101fe101fe4410e5a11aeaa441410e410e5a17eaa889d0e4d7e4eaea445594d1e45521bf218f214f6a9deacaea96a2dea8eaca213f99d2e6a21af26a219f0e6a217f80e96a5a5a96a6a212f6a5a5ad8fe6a6a9939d6a9922002e6a08905a5a96a6a211f094e09d0e2d0efa21e0216f20e2bfe0e10e220ef20e2bfe002bfe1fbfcaca11ebd00215f4a1e1ebeb3e022e00eeacacad0e8d8990e8d88d0e8aa1faf0a0a88ea8553e8220ef82550a0a54d4d5eaa1e9d2e9d2e941411e41eaa1f9faa1e9d4d4dd1eea1eaa1e91eca8a208f0a9c3d008aaa15039c8a207f0d01fff1aabb,0x701e7ec0b3f1e700876a875a5a32e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 782 [0x54107d63f235410723f73f54107235414fe07684a234107c84a2341074a2281841074a2285841074a25417a07a9594a2541008594a254081008594a2184107594a25841074a2541dc074a782354080084a782318410084a23540870084a23184170084a62350810084a623181074a623581074a62285107594a6251074a6351092d74a63517074aab2540810084aab21841074aab258410723e7d18410723e7d584107592f235410723541d03f07592e7d54107228e7d54107623e7d5107ab2e7d54107482370d54072370d5408072370d1841072370d584062370d5841076ad23541076ad2370d5410082370d5410d33f0823453f5410722870d5410759270d5410762370d5107ab270d54107353f2354107562f2354181d008235410ed07235410ed81d00848235481d07a92354181d00823540881d07235408181d00823184181d0723253f4181d072358481d0623584181d0722854181d076235181d0723503f541072361e5410723053f541074dd235410768232b4107c8232b4107a9238b5417238b540817238b18416238b184107238b584107dad2354107dad238b5410082354190e07238b54190e008a920d2354100820d235408100820d2318410720d2358410723541d0e0720d23541d0e00820d235410d43f08d62f235410720d23123f410723c6d18410723c6d584107c43f2354107233ae54107482365d5107,0x285d318106285d35810638285d51064a4c354107572f23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 556 2513 [0xea2e82e2bbbb001b6f207f820ec8fe7ad7e6a2237f2235f20ec8fe24e6a82821af22ec8fe5e6a0e291fe21b7a1b7ac8fec8fe7a1b206f7a2e6a227a1b26a6a881e3f228c8c20e8c0e2d2e262236f28c3322e6a1e291fe0e8284e290e28c8c28c205f0e2398828c226a6a22fa0e260028c3322e6a2e8284e290e28c8c204f23988226ec0e6eca6fed203fea600e65acac2e6caca60eea6ca50052d22eca6fe2dfe002ea08a00efc0e020e0ac002b06dfdcb0cb00fb0fb00fc4afcfc00ca0fc00fc4a4afc5e02dfe22dfa2622fcfc2fc4aec4a4a9a4c76aeb4aea8ec6aec4a08ec8fa8eb6add3e6a226f0e6a219f182f182f6a6a1b1b182f202f0e6a1e2f28a8a26a6a3b333b1e6ad6ad6a9219f1e6a93993d6a06a6a0e4a006a4a6a6a3e029a9a0e03babab0eb6a4a4a06a6a4a7e028aea225ac0e2cb1e2fb0efa0e2ea4e8281e25bb2bbbbd201f82eb6aea4a088a8fa28ec6aec4a2009aec700e200e20080e22e0220e05500eac05fbfb00ecb00ca00e51e0caca005d6a06a6a0e4a006a4a6a6a3e029a9a00e7aabab0cb6a4a4a06a6a4a3e04c6ad61e6ad7fe88a8a81b1b1ed7fe2e6a225f8839891b1bd7fe200f9393d0e606060e03062e6a4606630096e00e200e21e022e05500eac05fbcbcb0caeaea1e05266226620e15ef4e25ca5cabbbb15ef1fffca5ca5801e800e81e080e06a805a5a3005500e01fe05aaeaea1e05,0xac00fbfb00ecb00caeaeacaca2e0ca0e4aec4cfe4cfe4a886a6a34aea1e058a5225ac0e2cb1e2fb0efa0e2243f22eacaeaca0505d240f4a4a8a0e8fa836a84a801e800e81e08053e06a80e0eaea0e054c4cfe4cfe886a34aea1e871e0dfe886a6a1e8eaea61c551bcf23ff870dfe80dfe836a88a8a0e86a6a1e144f36add3e6ad4e6a242f3e6a6302fe0e3144f23ef6a6a09a00e800ab007adb6acb06a02e6a4a5e6a6e04cfe085e106fd1e6a834e6a0e8241fae6a84a03030e03106f106f3323df30303030304cfe0804cfe080e3007a3007ad6a306a06a6a4a7e6a7e049a44d848844aa441ebd949449a4844d48eace408a0d0d0e3d0e300ab0300d03142e10500e55b00e52e04e500e802e81e05acac00554e85ca5ca1e0ca5ca58c8cec8c8c72eec27e8cec21ff1e8c773e8c20cfca7ca0e7002dfe2dfe0e08a0ea2e0ac02b0cb0fbfc400fc44fc0ea00ca0ca5e00e0dfe1e821ef176f176f88bbbb176f20bf0e81e6f2e8ea88a5ac85fb88cbcb2e85588ca5caca5886a9a9a6a6a23af239f6a6a234f233f6a6a22df66aa2fea2fe2c6a6a22bfa2fe6a6a229f6a21dfa2fea2fe6a6aa2fe20af2c2c0e6a1e5f996a6ad6a6a66ad8c3e8230f822cf0e8c8822af8c1e821cf8c8c888c209f220e81e4f8894e8ec8c00ec21bf1e8c78c8c208f7722dfe6a20e2dfe02dfe2dfe0eea2dfe002dfefafa226a6a0e2000e2ea0e82,0xe40e50e450e00e5744d0e3d1e412e40038fe40e545450e4001e3502e596aca124cf2ea1e1f33d6a6a30e7a997a93392324bf330e6a331e0f93d6a1e380e4936a6a0e4324af43e34331dff9370e8d0e80e787878a8a82e6a2e22e88a881e70e898a220e8488440083babab82e6a2e24e893e48902280e70e674e45600e65acac2e6caca6606ca50053e7003e7cb0cb00fb0fb0074aea0ea00ca0ca3e0224220e410e23e4d24e4210f3e42244ea2e41aaaa49a994eaeace4774452e4ab3c3c4116e4aa4452e4550e49e52242ea44210e24e12e21e11e2eaea2e82e40e02e86a81e48ea0ea0552e86a6a2e86885663e868581b9f250f61c24cf8863663e6a257f260e8a666a6a196f02fe02fe62e6a255f666a6a662e6a36196f24ff6902fe924bf6a156f156f38d3e6a33880e8f0e8f8156f3344e6a0e8254f6e6a0e8252f1e6a8343156f156f3324ef30e6a30e4324af0e6a8346466446d6a46a29a9a0e43babab42e6a44252f04e6a006a6a6e409090060e2d0efa1e28d24df28225000e520eac4e2ea2e25005668622885538aea04663660e8f244ea404fe884884482bacac5e21e8ea2e48ca0220e8ebd44d4829a9a40e1aaaa49a994ea3e40cad5e4ca4aca0e04c4c600d66221e1993e0d2e0eaea0e04d3d44d43d8a8a455ab3c3c415e45b3e42e55b49e50d3d00d03221e1994e10e013e0110eaea2200e20020e02b2b00e,0x5a45fe45fe4e5a0e71b21b71b7271b25e5aab5a214cf02d1e45fe20e5a26bf6e5a1e45fe00ee5a22da021e02da025e5aab5a20a0a21e9d2e9d90dee1ca03ee1881a0e802e3aca3a3a23a001e3a884882e402e8ea0082bacac2e8caea880e0ca00ca1e74475e48a0ea2e4ac42b4cb4fbca2e4caca00ca1e7440e72e42e747474e4ca1e40ca0ca0088420e488440e8cb8844fb424888e422886a268f266f6a179f263f6a25df6a6a25bf9a9a6a66a246f6179f2c2c0e6a2c6a996a6ad6a6a6d60afe0e8265f80afe262f225cf8229a9a2259f258f88245f244f880afeabab0e820e890e89a29a25a899d1e899267f1e788771e86a88255f8242f85a8a8a4e899889880e4881e41e8254f488241f4a880e5a4e8991e80e9d6e4fc253f3e400aaaa99caca214f6a9ea48ec6a62ecec213f99d6a6a5a5a261f6a6a26a66a5a0e6a99896a0e91b1b212f6a9d6a992e46a252f2e46a6a499890eeb6a0e4211f493e01e89800aa260f25af1e8210f1e8251f8aaaa99caca90fe51ecf5cfe8773981ebf25ff1eff37d89825ef1eef39c4125ff54250f23ff454533d9c77261fda77325ef9c9cda31e9c2e78a8a324ff323ef1e9cdada4e3d9c0eda1e4da30e43444e3434324ef43323df1e434304e3774410e410e4aaaa5baa0e1aaaa41410e410e5a1aa13eaa5ad0010e0aaaa41015a5a1eaadaa12eaa1e11f9f1aa5542e70e4aaaa4111,0x27720e5ad1e45fe226cf04ee]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 784 [0x794e623511a0086235111d076235111d1a0084862351a07a9623511a0086235081a0762350811a008e862311a076231811a073fd62311a076233ed11a07a862311a076235811a073862511a076228511a07886351a068863511a076b623511a008623511a0bc08b823511a07b8623511a0084810d6235100810d623508100810d6231810710d6235810710d6228510710d635170710d23510bc710d23511a07b8d623510746d623508100846d6231810746d6235810746d635170746d23510bc748d1d62351008d1d6235081008d1d62318107d1d62358107d1d6228510759d1d625107d1d63517076231fd510762364d5107623511dd074862352d5100862352d508100862352d1810762352d5810762378d5107263f623510762300e5107622852d5107628952d51076352d5170786d623508100886d6231810786d6235810786d635170786d23510bc78fd623510772e62351076235145e0768ab234107c8ab23410738ab218410738ab2584107ab23b54107ab2395106a9baab2541008baab254081008baab2184107baab2584107ab226d54107ab6235081008ab62318107ab6235810727fd318410727fd3584107063f235410723541753f072e1e31841072e1e3584107653f235410723541092f07a9235415ad00823540815ad0082318415ad072358415ad0748285d35107a9285d35107285d35103c7285d3508107,0x62f6d510662f7d5106edd623510]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 623 2683 [0xe2d2e5ad20eee14eaa117eaa8a50eaa0eea4a1f3f6a9ca1eaca96a10ca12caea1f2f96ad0e6a0e7a997a996a6a26a0e5a0e6a36a1f1f96ad6a990082e4a6a6a04a221e5a94a001f0f0e4a1efa2eaeaca210e22e12e21e11e2eaea3c9fe1aabb101aa1aa101f5a5adc9feda5ada5a5adada1bdada5a5ac9fec9fe2eda5ada5ada5ada5ada5ada5a0eda5a0b7fda5adc9fe0eda5a05a5ada00da06eda0da2e0da0da0da0e00b1fda020a22d220a0a990e80a0a0e20e0a20a20a332e20a8a3e20adada8220a0a388988990e8989880060085a332e899a880e900dada8903030e0a0e60a0a11ca6002e12e6caca61e1ca50053e0a003e0acb0cb00fb0fb000a0a0e10e0101e0a15e07a2e67a90e28a8a667a7a331e64e7adada6a36a360d60e7a900e609a023e5a5e96e00e200e22e12e05500eac05fbcbcb0caeaea1e051e028aca22e10e2cb1e2fb0efa0e21e1ca2112122ae14ccefecefe0a283fe9ca100afa2983fe21ca7a8a7a2991e7a99d7a3e83fed83fe7a5a7a97a1e90e7a997a7a997e7a90cefe02cefe0991e7ad83fe0e90e7a903e90997a7a997a6e09201e200e21e020e045fe200e900aa1105500eaa2e050a01e0a19fe14cf0a0a8a8a0020a45fe20a0e90a0aaa0a0a110a0aaa5aaaa550050a0a000e0a09090045fe020a0a0010a0a00aa1e0aaa002b3e00e20e00a1efa291e245fe6e25aa5bbbb05255b2051c1c,0xb0b8a8a0e0abab00e3c00aa00e2b0aa5aaaa52baaaa2b0b0bdad1e0b11ab3c3c0e0b4e1293f1e1aa0b7e10b0b5ad1e0b10b10b1e5a1aadaa331aa1292f1eaa5aa51eaa2b0eaa0b0b5ad0e0b10baa1aa33d1aa1291faaaa5aa51eaa2b0eaadd551ad0e1ad10c1d1e3a101d1e1a1d3a3a1d31551a4f3a3e15331feaa128af542bd284f27ff281faadaa2a07fe139f33d31fe75a5ada3289f1e731fe31fe0e5a1e78a8a3283f327ef331fe31fe33d31fe0e5a30e0f1e3d31fe0eda0e431fe31fe4431fe31fe330f2f0f2f0e5a0e3286f2a2a4400331fe31fe33d31fe0e5a30dbf1e34d0e3d1e411e415287f41e15285f0c0c5d0e40055c3503fe03fe30e10e53e0a30f2f14e0a12e5d550e0a2b282f2b2b0ecf0ecf311552b40e73d12eaa10e5dae707281f73c3c77abab71e10eaa1e52e2b0a2b4d3d4412e450e40e52bd2e52b48a4d0e43c3c44abab4aa3e40e55b5b4451e2b08a0d0d0e3d3c03c00ab0ab0014eaa1e55b00e50e053e2baaaa2227bf2c277f1e2c275f2c25df2c2c273f9a9a2c62c270f626ef2c2cabab2e2c6a2c1e2d2c2c6d6d1fe0e2276f1e40fe274f225cf3e2272f226ff226df40fe20eab1e280e295e20a22d0e27a7a1e27a27a226cf5a28a8a5a2e2881e0a2279f5a2e232e21e7a1e27a27a226bf5a22a2a5a2e2880e227af2278f5a2e230e21e0a19fed0a0a1e1990e12e0a12e0a0e1eaea20a0a25a0,0xc5fe1aa2c7f141d1aa1aa5a5adc5feda5ada5a5adada2c6fda5a0a0ac5fec5fe4eda5ada5ada5ada5ada5ada5a4eda5adc5fe0eda5ada5a5ada44da4da5a0fff0fff4eda5ada5ada5ada5ada5ada5a4eda5a4d0edad1e413e4112c5f43e1416e414141e13e0ada0fff3e0a10a33e1d0e15e0a10a311e52bbf2b2f09b9c31aa2bd2b0d2b39caa3a2baf53a2b1f2a7f2acf2bd2bcc33d9c0e0bda32b9f30e9c5a3e78a8a32b0f32a6f1e9cdada35a1e3d9c0eda2bff2bcf9c9cda32b8f9c9c335a2e32b4f2a2a32aff2aef332a5f02e9cdada35a1e3775ad1aaaad12b7faaaadaa3e78a8a12abf4410e5a1aa12eaa0b0b5ad12b6faa0b0b12aaf15a5aaaaa1e0baa10eaa1e1299f1aadd0e3d3a3a3d1d3a1d138fe3a110e52b3f0c0c5d3a52a9f001e3110e5773d0e7072acf73c7ab12e0b0e177aa7aa0e5dce52bdd3d33dd3d8a8ad2b2bab3c3cab1d12aaf0e1d1e1aa0e52a9f2e55bdae52b08a0d0d0e3d0e300ab0300d03142e101e55b00e50e05e52b298f9c30b110aa12bd39c8a2a1f3a0b3a0b3aaa297f53a5a5ad9c9c8a0b9c9c2a0f0b9c9c0b9c0b0e9c0e0b9c0b9c1eda296f5a9c9c0e39c9c0e5a35a35a5ad9c5a9c9c2a9c29ff9c0029df2e9c29cf9c29af9c1eda295f9c9c5a5a00e30e5a35a35a5a0bd0b0bd0bdadad11d000bab3c3c0b11e0b10b0b2e1aa0b11294f1e1aa0bbe10b0b000b0b01e0b10e02e0b00,0x2fe02fe0d0d0d0eda41a005a330003fe00e32e0302e3d3ab03033002a0d0d33d1bfe0e3002f9f2e41bfe1bfe0ab9b35c0032f0f9b39b31bfe000cfe0e039b9b02a0d0d0eda41a005a330003fe00e32e0302e3d3d03033002a0d0d33d1bfe2e32f8f4e41bfe1bfe2efe2efe9b35c0032ebf9b39b31bfe002efe0e039b9bd2a2addd0edad2eda2addadad12e29fe2e129fe1c2fe1c2fe2e144e142a2a44dd44d11dd5a45a442a42a4413e41e26fe4412eff4e423fe0e419b9b070d1e3d2e3d31e1d6e11e5b8fe15ee5070d070d0e3d0e30005fe01e300d03145e105b8fe05e502fe02fe5502fe3e502fe02fe557d32a62fe62fe770000fe7040c0c06fe0cd4d31bfe32a143cfe0c53cfedc00d55dd1e0d40e05d0e03e54d0e39fe05330cfe39fe39fe0e59b541502daf17fe9b3bfe32bdd33bfe2d9f5d2bd2cdf8a22fe00fe8a8a2b3efe33d3bfe7732d8f77332cff33bfe3bfe0e78a8a332fe30e3bfe1eda3aefe1e3d3bfe0eda2dbf3bfeda332d6f2d5f33bfe3bfec4fec4fe30033bfe3bfe332ccf2a2a32efe3ab71fe71fe1eda359fe33000b0bdad0e12d4f1e0b1440e0b11e0b123fe12a5a5a1e0b18afe1e1dd0e3d3d33dd31d52d0fd550052cbf0c0c5dd539fe1e31e10e52b2b02e73c4fe1e72e5d0e72b3cfe0e31552b700e3d1e0140e0550e05d02b0552b7d0e3773d0e12e7d8e70700fe73c7ab117aa1e72b2e72b3,0x70d1e3d2e3d31aeaa4e5d3e51eaa9e2b4eaa070d1e3d2e3d31e1d6e14e5d0aee52b2bf3fef2fe00f1fe41e9b53fe0e0abab00e3c00aa110e01e09fe1e030cfdc470c7dc53fe1c01bfe34152e02b7b2b06fe318f312f3cd3cab3cabdab305f301f2fdf42f7f2f6f41aa1aa0000fe0e7b06fed06fe52eef53fe2eaf2e9f00fe7b06fe2b7b7b008a001c30bf308f31bfe453fe53fe502f2f8a0e0317f311f002fcf4044fe44fe0e017fe9b9b1c02b5e02b002b5dfe2a70c7d1c1bfe34150770077316f310f30af307fdd2fbf2f5f22fe1e1c5d5d5bffe22fe2b2b1c1c0707fe2a304f300f31bfe1c1c2edf1c50bffed2a2addd0eda2f4f1a5a1a5a32e77fe2e377fe3c0fe3c0fe2e302fe32ad3e3d3d8a8addd0e31bfedd3e1bfed1bfe2faf2f3fda5ada5a32fe4e02fe2f1f2ecf302fe3c1fe32fec1fe32cff31bfe1bfe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 789 [0x62285170716d6351707649351707886357068863517076d82350810086d823181076d823581076d822851076d8351707b3d6235107486b623510086b6235081008e86b6231076b62318107a86b6231076b62358107386b6251076b62285107786b62351008886b6351076b63517076b6235170086cd6235107edd6b6235100862351372f0790d6b62351008c7d635170762350dd0662350dd1076235cfd0662351cfd0762c9e5106623ce510634e6235107623534d107a862310bc7fae6251066250e510678623510bc088863510bc7635170bc76235170bc084891d6235100891d623508100891d6231810791d6235810791d6228510791d635170748d62351076235184e0748b862350748b862351008a9b862351008b86235103c08b862350807b86235081008e8b8623107b862318107a8b8623107b86235810738b862510766db862351008b862285107b8622835100859b862351008b862893510080ab862351008b862351092d0888b86350688b8635107b86b62351008c7db8235107b823510bc7b8623510bc0861c235107b861c235100864eb862351008b862351058d0890d623510790db8623510082c625106b82c625107b82c623510086260d5106b86260d5107582fb862351008b86351707b862351700825d623508100825d6231810725d6235810725d6228510725d635170725db8235107623517cd07]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 811 2646 [0xdfdd0edfddddd33bf00fe376f2b09fedc2bdc3c3cdcaa11d1aaaad5009fe5ddcdcd4dfe4dfe0dc2b09fed09fe2bddd17fe1135ffd2bd38af376f35cf34df4dfe33bf8a7d0b0b34cf8a0cd0cfe3d15dd00fe17fe1d30cfed1d70edc4dfe0c375f0b34bf8a0cdddddddbefedcdc00fe00fe4dfe376f77ab3c3cabaaaad0e1daa0e00fe006fe06fed06fe06fedddd35bf34af00febefe7d15dd8a40b4d1e5ad2e5ad5a41414d1339f410e5a10bd1d0b150fe4410e5a10eaad06eeaadddddddd1338f1dd414150fe50feddddd0b0bd1111cf5a5a11cf0e50fe4339f4338f1441e10cfe3114141dddd1edad2edadda1e1dde1337f0cee1dddaddad1d0e1336f11d112e2f0e1dddd3eda50fe150fe1e1337f1336f112e2f14114150fe1dd1dd0e1dddddddddd39fe38fe0101d0c0cd2e15c335cd4d1d1d400330cfe5538fe9b54150534bfe331f501c31ef2a07fe32af326f13cf33d4bfe773330f32ef0e34bfe4bfe0e78a8a302fe34bfe4bfe33d4bfe33329fda33325fda330ebf1e3d4bfe0eda44bfe4bfe0032ff033002e332cf2a2a0e0302f4bfe0328f400324f40008af0e30774413e43e72a2a4412a2a10e5a11aa411d41108ff1e10d0e3d0033d0314f6fe0500e532bf0c0c5ac0e055c3503fe03fe355327f155322f11e53d00140e052b2b410e505dcdc03e52b2cefd2b2e0771c770e377ab733d770e177aa7aa4e5d6e52b,0xf3aef3a9fda344fdadcdc32efdac1feda0cfe0cfe32fe32fe39bf39af38ef0e8a384f381fdada0e0cfeab370f5a367fda356fda351f5a0e32fe1b02fe02fe344f02fe02fec1feddda3c1f0e3341f333a2f3300e3399f2a2a380f335a5a366f1eda5a1e303fe3341f3c00d32efe5e33cddd0cfedada3ccf3c0f3b3f3b2f0cfe0cfe3a8f3a7fda340fda0cfe0cfedcdc0da0da0cfe0cfe2efe2efe398f2a2a37ffdadaab71fe71feab36ff5a365fda355fda350f5a0e2efe05c0340fab00dddaddad0e1e1fe1dcdc11c2fe0e1397f2a2a37ef112a5a5a2a1e129fe1e1fe11c2fe23fe4e1dd0e1aa1aa4dd0cfe323fedaadaadddddd113adf3a6f133ef1dddcdc4141dd23fe23fe396f2a2a37df112a5a5a2aaa435ffdddd40e23fe426fe433efaa440e1d1d41144ddaaaa4d1aa1100cfe31d11349f2b348f40e12baaaa478b418a0773cfe8a08a0dd30cfe1d5bbfe09fe0000fe41501e3d31e1d2e19e538df77377f1e3364f2e15b8fe04ee5d55d77d3d2e3dd31d1e153a1f55b8fe055395f7737cf3e336ef1363f2e10039fe6e52d2fd5118b0b0b3cfe392f0b0b162fe62fe08a8a00fe1edc30edc55effe5dcdc1e336df1362f110e5effe53cfe0e2bd02e2b160f52bd2b0edc05edcd2edc1e5d533cf509fedca8fe0edc38cfdcdc1e336cf0a361f34ef0a0e3cfe33cf5d389f30cfe1d0e509fe0c0c00fe391f0b0b150cddd0e,0x53a1f2e312e50c3e58a8a1e540c0cd0cdd0c40c0cd0cd0c0c5503fe0c13df0c13df5c6c6c0c0cd6cd6cd0c10c0cd0c40e0c62fe0e0c5d3cfe33cf2d0f13df13df2c5f287f02a006fe2ad0d35c32a140501e53cfe3fef3faf3f1f02a2a32bd2b04dfe2b32a3fcf3f9f5d2bd3f0f3eaf00fe2b53fe2b8ad8a33d2a8a8a3fbf8ada0e33f8f32e2a0e8a33eff33e9f30e2a1eda38a1e32a2a32e2a33f6f2a2a33e2a33eef0030e2a1eda32a1e38ad8a8ad8adada2a0e13f5f5e0b0e8a13edf4412a5a5a1e0b18a1e1dd0e3d3d3d1d50c0c5160fd562fe5dd53ebf001e31e10e5dd3d3d1d0e53ebf5dcdc0e52b4dfe8a000fe2b2bab3c3cabaaaad1e1aa0e55b5b5d51e2b08a053fe0d0e3d3c03c00ab0ab0014100aa1e55b00e50e05e52b3dbf3d8f3cff3c5fdcdc17fe17fe7736af353f17fe044fe0ebfe0022feaffedd772b7dd0e7affe3d5f3d2f3abfebfe4435af8a00cfe32ba8fe7739ef0b0b359f8a0c22fe0cfe3d15387f2b386f00fe2b2b8a17fe30cfe1d7002e0f4358f8a017feaffe3daf3d7fdd3cef3c4f5d5d5dcdcd2bd2b22fe22fe38ff8a8a385f2b0e8a2b369f352f22febb1c1cd9fe1cbffed3d4f3d1f30cfe3aafd9fe5373fbffe2b372f39df8a2b8a2b00fe371f357f1c1cddda3c3f0e3dafe3dcdc33c0fe0e339cf8a8a382f335a5a368f1eda5a1e303fe3dafe33c0fe32fe3d3e33cdddadad0cfe3cdf3c2,0xe18a8ad2a110e7429f5e0b2e74737df1e2a117aa3e8a8bd0b0b162fe62feb5fe8a8a0773d8e70737cf1e31e17762fe8e5dddd11dddddddd0c10c1bbfedbbfe11d40cd422f44befe5c335c41140c0c8ad32a0e5bbfe8a0000fe50051e7dd0e7d3e72b8a8a2b00fe7ab3c3c7aa1175778a8a7752b8a8a2b702eaf2a3d00fe3e700773c73c77ab7ab007717177aa7aa3e05e70b0bdc392f0b15dd00c0c550c0c36c36c0e0c0e5d5effe0e3150c5dd541bf41af55419f0555c3503fe03fe355418f155417f11e56e8a331e2a32e8a6e14e541bf0aee52b2b9e8a332e2a0e32e2aab8a8a4e1aa1e5d41af3e55bd8e52b6e8a331e2a32e8a6e14e5419f7e51e2b3a4fbe52b2b9e8a301e2a03301e2a038a8a5e11e55b03e5d1e03e2b3a4f03e52b6e2a331e2a31aeaa4e5d3e51eaa9e2b4eaa6e2a331e2a31e1aa6e14e5d06ee13e52b2b1e8a008a8a0040bf0e03a0f008a8a1c2b2b0e0abab00e3c00aa112e02b0009fe09fe02b7e8a413f2a3cd2e2aab8a8a1aa1aa411f40ff40af409f402f00fe5d506fed06fe5389f2e8f00fe2b06fe2b8a8a3302a2ad0eda2a2a5a2ada2a2a4e3407f2a32a0e33a2fdada0e3d2a3e30e2a2e36e2adada2e2a4e1406f04ee1aa06ee16e8a5a5a1e2a5a19eaa44141440ef1405f410e5a13eaa0e8a139ff4410e5a14eaa0d334fe1409fe7b7b0d0b0b17b7b55077d2e305fe737734b2e1d712e70e,0x42a0c44dd44d44dbd5adbdb442adbdb4413e40c444ef0e48cfe0e42edb0e49b23fe423fe9b9b1e0c550c0c5b5b36c0c0c11555b50e5b5dd55d0555c3503fe03fe355d155d13e58a5bdd0e3d5b5b3d1d0e5b5d0e502e31e10e5160f5b2e51e5b1e3d33e5b1e1d6e11e55b7e5d2e55b01ee5070d070d3d2e305fe03e3d03145e1f6fe02e5d0c0c55c3503fe03fe355d155d13e5396fe440f50e0bb05053efe33d96fe773343ff778a8a31b30e96fe1eda3aefe1e396fe96fe3e3d96fe0eda44da3343ef033003030e0303030359fe7e3774415e41410e41410e418afe7e10d0e3d1e0d03140505d2e0505050504e5007700142e03e52e0ab3c3c00e12e02b2b08a8a502b43cf438f432f702a32b421f00fe2b2b032a431f7420f8a2b41ff772b02b00fed0e2a0e3430f6e7f3fe7382f5a1a1a5a6e2a3e33cdadad2a2e742ff1e72a2a2e7f2fe7381f75a7ab5ada75a3e8ada437f0e342cf332a2e3424f00380f5a1a1a5a331e2ad32a3e33cd1e2ada2e2adada435f42bf2e2ada2a2adada423f0037ff1e2a5adada5a3e2ad0e8ada2a0e142af6e7f1fe737ef1e2a4e8a4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 746 [0x62351b2d0762ddd5106627dd5106fcd623510762353dd107a86231092d719e625106628bd5106486492351008649235081008649231810764923581076492285107fb623510762351c0d074878623507a978623510087862350807786235081008e8786231077862318107a8786231077862358107387862510778622851076279351079a625106627b51068848635107a98863510788635103c7886350810788e86310688631810688a86310688635810688386510666d886351078862851068862835107885963510788689351078863519b078863510b6d7886305d1068863d3d106886ea5106886ca5106886235081008886231810788623581078862285107880a635107886351092d78878635107623519b0762ea510662ca5106f1d63517076351f870748635706486351707a963517076351703c763508706635081707e863170663181706db6317066330d1706a8631706635817063865170638635170766d6351707635170bdd762851706628351707b5d63517076b7d351707ba6351707596351707635176a076893517072935170629635170762351f807486235707a962351700862350870762350817008e86231707623181707a86231707623581707386251707]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 1116 3526 [0x30e4050d510c1d2e0d00111ad03fe1a1a115c1a1a1e014112e01a1a2e100e14d44dbd1e4d4dbd4e4d0c0c410e4dbdb331e413fe4291f45d50e5b4d5bd4d4dd5bf6fe4d1a33fe1ad33fe2e5b33fed1a44d33fed3a43ad4d0e5b3e43a43a4dddd0e39fe2d3f0e39fe33fe1a1a33fed43ad3a45b8b5bddd0e1ddd5b333fe3d5b33fedddd113fe113fe428f41ef404f3f4f39fe442d3f33fe1a1a33fe43a3a4d0c0c426f10e39fe5c335cd4d1d1d2e417b106fe470f46cf3cd3cab3cabdab467f463f460f445bf45af41aa1aa5b7b5b5b00fe7b2e5b449f5b425f403f00fe7b06fe2b7b7b6c0e046ff46bf0045ff406c0cdfe0e04efe06c4409b17fe017fe9b9b1c057e051e05dfe2a78bd1c5c34150056cbb007746ef46afbbbbdd45eff7febb6cbb451f0ebb5dbbbbdbbbb3ffebb6cbb25ffbb1e8f22febb22fe1c1c0707fe2a466f462f35cbb7afe440f050522fe1a2a1addd331adb2e1a31a30e1a1e31e1a3095f1a0e302fe32a1a3e3d2e31b0c1bddd0eda5cd1b3e5cd5c45df458fda1b1b5a1b0c1b450f0e1b69fe6bfe1b43ff1b1e5c1b25ef1b1e7f32fe1b32fe5c5c02fe02fe02a0d0d331a41a005a03030e032e0303096f00e3d3d0302e306c0d0d33d5c2e345cf4e45c5c06c044ff0e06dfe9b343ef031e5c4409b2efe02efe339b9b3a2a3addd111adda1a1a3a3a2a0e1ad3a13a10e3a1e13a3a13a1090f3a0e148e1,0x5c1e03fe1a1a3a3a2e31e5bd46c4dd5b05fe4d2e5c1e03fe2e5c4daf3a43a4bdf6e41e5c3a442df6c6c3f7f5b481f5b342f442d7f1e5c43a3a41ad1add4d4dd0e34d9f1a41a4bcf6e442cf3407f3492f096f480f341f44341a1a3d1e03fe3dd03fe1a0e5c0e1a2e346c4dd46c4dd6dfe59fe4d2e5cdd5c5c03fe5c5c4d8f4d0f6c6c4bbf3e44a6f4449df42e5c442bf6c6c3f6f491f2efe47ff340f32ff442d6f2d5f1e5c42b8f295f41a0c1addd0c0cdd0e1d1a0c1ad6cd0e1ad1ad1a6c1ad6c42af0c0c1490f090f47efe1fe129fedada1a1a126fe80fe98fe0e1a1d1d1e1a1d11d11dd111ad0e1ad0c1180fe98fe2e1a14a5f149cf2e1a2e141e1a1d001a1a330e1d0e1d115440c0c440c0c1e40c1e413fe12e4d0e4d0e45cdb403fe03fe34426fe4454d50c0c1e3ad1011d1d0c0c1103fe6c6c115c6c6c0c0c0e1a6c29fe110e0c2e13a14d6c4ddd46c4dd8cfe8afe4d0e6cd6cddb44d6cddb44d6c29fe80fe98fed44d2e41edb4429f6c6c3f5f48ff23fe47df33ef442d4f6cdbdb6c4dd1e4d44dbd1e4dd40c0c5e41edb414d445b5b3e4dbdb331e413fe42b7f292f445d5d44d111ad1e4141a0e10148ef1a0e141410e4001a1a333e154d441ad1e43a3e43a3a43a4e43a43a40e3a13fe43a43a3a54d111ad1e411e41e1a0e14141d0e41a1a333e150d00dbd1e0d0dbd40e02edb013fe2b6f4d0c0c4e05cdb003fe03fe,0xe004f6f6c4e1fdbfe6c6c4c3f2e46c4efe4efe4432f6c6c3faf498f17fe486f6c4efe4efe6c42bbf298f41c88fe63fe9afe0e050d6c0d4efe1e40dd0dd0e06c0088fe63fe0e0507ffffe004f0f04efe004e8f06c4e0f2e4017feebfe002daf1c4e05c5c003fe03fe30e4110d500dd050c40c0c770c0c4faf6cf0fe6c0c0c497f8b0c0cdd0c1c1c0c5c5c0c03fe03fe30c0cd40c0cd10c0c50cd50c0c3e044fe000e0c0e003fe03005c05c0c0c1e0d4400d440c4d00508bbb6c6cd44fe88fe63feddd506f0e6c4fff6c4f9f3ffe6c3ffe4f5f6cd3ffe6c3ffed6c4dff4d2f6c6c4c2f4b6f4affbbbb4adfdddd6c3ffe3ffe6c431f6c6c3f9f496f22fe485fdddd6c3ffe3ffe6c2c7f2baf297f28afdd46c6c47afe3efe44ddd6c6c505ff8fe4f8f4f4f4eef4edf3ffe6c3ffeddfe4e6f6c03fed35c35cd5c4def4c1f4abf4a8f4a1f49ff1414495f22fed9fe331f1c2d9fbefe5d51a0c1addd0c0cdd0e34ddf1a0c1a4c0fdb2e1adb1adb430f0c0c3494f095f484fdafe377fedada1a1a302fe03fe03fed1e03fe3d1e03fe1e1a2e31b0c0cddd0c0cdd69feaefe6bfe03fe5c5cd2e5cd2e5c4dcf4d1f0c0ccafe4b5f4aef1b1b4acf4aaf4a7f4a0f49ef1e5c42ff0c0c3f8f493f32fe483f344f330f02fe2d8f3e5c2c6f2b9f296f289f1e5bd4d4dd0e34dbf3a43a4bef6e442ef3408f35b482f5b343f44343a3a3d1e03fe31e,0xe17754ff71ae7544af445f4e50e0773efe0734b4b7705fe4b4b7734b2e1d71ae70e50c2e554af10e5070d31e05fe2e359fe31e1d2e11e305ee55c0e3be5070d1e3d2e359fe31e1d2e11e305ee503fe0e3be5070d1e3d2e3d31e1d6e105ee5444f6e15e5070d1e3d2e3d31e1d6e104ee5d55443f6e15e5305fe7afe05051c475f2a07fe540f53df33d05fe2e73544f369fe6bfe330e05fe1eda0e305fe05fe0e78a8a302fe305fe05fe33d05fe3353ffda3353cfda5e3d05fe0eda405fe05fe0303006dfe1e03030302e3541f2a2a0e0464f05fe053ef40053bf42e3abab07744144141418cfe1e41410e43e72a2a4412a2a10e5a11aa411d45e17700140e52e00e300e10508a8a04e500e51e00e30005fe0377002e1d016e7002e5539f10e53d001455d7702e30d100e1005004e543df052e0771c770e377ab733d770e177aa7aa0e70e50e71e544af445f8e5070d1e3d2e3d31aeaa4e5444f3e51eaabe54eaa070d1e3d2e3d31e1d6e10e5d2e5443f4e107ee50c40c0c533f0c40c0c770c0c5b5b4f2f6c0c0c4c6f0c44b0f5b434f0c5b8b0e5b0c1c1c0c59afe40c0c5c5c0c03fe03fe30c0cd40c0cd10c0c50c427f55b0c1e5b0c0c532f531f4451ff5b449f5d50c41c51ff1c509f502f5b5b03fed35c35cd5c4f1f4e9f4e2f44c5f4c4f41414433f40cf499f5b487f426f540df50d6c0dd508f6c6c4efee7fe6c4fbf4ef,0x10e5a10e0b150fe0010e5a10eaad04eeaa0d0d1edad2edadda1e1dce15b5b0bee15b4b0e057af577f0056df43abf03efe0e005fe4b00e30e41105500dd1e044fe3e08a8a0e05741e7573f4b1e70c6e73efe705fe4b70e377d470e13e750ff1e7000e7034b4b0005fe4b4b770014400d444e7ae08a8a44b4b0e44b4b579f576f572f570f3d34b305fed4b56cf569f14143aaf2edf37cf5d51c1c7afe527fdd557f555f552f54ef1c1cd77d1eda568f2edabe3aefe33d00ee303fe03ee3d77d0e3d2e05fe56bfda7da567f55ffda55dfda55bf1e05fe0e733aef3a9f32f1f2ecf32e05fe1eda1e7302fe69fe6bfe05fe05fe3d05fe3551fda354dfda33ab3ab334d4d1eda566f2e4be3d2e359febe303febe34e4f0e304b0dd2e05fe0e356afda4b4b565f2e42e05fe4435f4b4b33a8f3a7f02ebf030e05fe1eda3559f4b4b05c6dfe04ebf05fed05fe550f4054cf433ab0ab30d77d1edad2edaddabe18afe03ee129fe03ee1774410e41445e12e405feda40e3448afe444e15474ddda7dad4bdda44d4b0e11e44bdada40e713adf3a6f12eff41eda141d1e7126fe8cfe4556fda1553fda154ff4d1ddd411aa1aa11dad44114412e4141412e4da330e46e1447e15d415aaaadad00141100da2e1d770e005feda00e300100e14e0aaaa0e05dad4410e411d7740eda330e44e1442e14a9f41aaaa2e0773efe770e37705fe733d77,0x5d2a33d0e2a5b6f2ada32a2a33450f0e2a35b2f35adf30e2a1eda1e30e2a3e32a2a31e2ada32a2a3344ff0e2a35b1f0030e2a1eda8e32ad2a2ad2adada2a0e12a2a1144ef1d2a15b0f4412a5a5a1aa187fe8e1dd3d3d1d5544df0e55b8a05b55ab3c3cabaaaad1e1aa0e55b5b544df1e52b08a05b0d0e3d3c03c00ab0ab0014100aa500e55b00e50e04e55a9f5a6f59ff4140f140f8a8a0044fe0044fe44fe0bb6e0597f0b0b588f7b7bbb34fe341500550e05a8f5a5fdd59ef59afd0ebb90fe90febb8a8abbbb0e8a0ebb1cbbbb1c1cbb05a3f5a1f334febb50596f8a505058cf587f1c1cdd1adb31a1a0e3595f8a8a1a335a1a1adada0e1a77fe1a1a77fe31a1b3d1e33cdddadad34fe59df599f544f0e1b34fe34fe5cfe5cfe594f593f1b0e8a1b1bda1b0e34fe1b58bf5a1b1b586fda1b1b02fe1b1b02fe02fe1b0d1a40e00e3592f2a2a0e05a1a0dada1a00084f00084f30d303e300dd34fe3359cf0e434fe34fe1e034fe03311bf11bf591f2a2a0e0ab71fe71fe058af400585f400b1fe00b1feb1fe0dd1ad1ad13a3a0e1590f8a8a3a11a1a5a5a3a29fe3a3a29fe13a44e1d3a114ddbd4414e413fe13fe58ff2a2a0e42a5a5a4aa0e4d0e426fe4426fe26fe4ddd0fefdd0fefdddd5b5b5005ab3c3cabaa11d1aaaad5b5b543f5bb5fe509fe5436f410fb5fe2b09fe2b4dfe4dfe00b0d1e5ad2e5ad5a01010542f5b5b,0x9e8a301e2a03301e2a038a8a5e101e55b03e59afe00e5038fe09e56e2a331e2a31aeaa4e5454f3e51eaabe54eaa6e2a331e2a31e1aa6e14e5453f06ee15e51e8a001e8a005b0e403b1f08a8a1c550e0abab00e3c00aa111e009fe5002b009fe2b7e8a003c03c00ab0ab8a8a100aa005b0e0505b5b0e03b0f000fe002b8a8a331e0da1a1a005a05a2a2a0e0330e030097f00e3d03e32a303306e2adada2e2a3e15b5b04ee1aa04ee16e8a5a5a1e2a5a1aeaa01010545f5b5b010e5a13eaa0e8a13aff0010e5a14eaa5b9fcdfe5b4f02a355b55b5b55d32a5b7f451f55b5b3f5aef5b55b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 753 [0xa9a8623107a8623103c7a8623081076239810648623581076235808107c862310648386251073862508107e83862106386218106a8386210638625810638623b51073862512a07380c25106382cc510648386235100838623508100838623181073862358107623b35107623512a070c2351062cc3510662354bd107623512bd076cde2351074ed62351076235a7d10748622851076228508107e86228106622818106a86228106622858106eb622851076228517a074b62851064b62285107628f951066228f9510736d62285107622894d5107622835081008622831810762283581073862285163862285107eb6235107623517a074b63510663f9510662394d5107a9ba62351008ba6235081008ba62318107ba62358107ba6228510762326d510731d635106693d3510659623508100859623181075962358107593862510759ba62510762351dc076c2e2351076235140d07a9623516a00862350816a0086231816a076235816a076228516a076289350810086289318107628935810738628951076289516a07da6235107d5d63510663e2d5106623c0e51070a6235081008e80a6231070a62318107a80a6231070a62358107380a6251070a62285107624d2351076235132d076235e0d066235e0d1076235b2d06]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 1468 2989 [0x5ad0e5a112a15a4411e40e5a3e40e1aa3e10eaa5a47fe415cbf8a141449ff145c6f5c3f5a5ad47fe0b0e5a5cdf5a5caf0b5a8a8a0b5a5ada5a0e47fe0e5a55bf49ef5ad8fe5a5c5f5a35c2f5a1b5a47fe47fe2e0b0e5ad47fe5a5a5d0f1e45a47fe47fe5c9f2a2a445a0e47fe2e449df4447fe0e45a5c4f5a35c1f445a3b2f45a29af5a35bff0e5a0b0b5ad0b8a8aaa11e5aaa149cf1e15c0faa2e11eaa100aa2e1d0e1d0e5ad1e05c8faad1aa10e5a1e00e1aa1e10eaa0bd0b0bd0b5a5ad0baaaa0e0bd55af49bf0b1faf1e0b0a1e0b00b10b3c0bab0b13e0b00b52b0e0bd0b0a2b474d1e3d2e3d314eaa113eaa08ee55b7e55eaa00b0d1e5ad2e5ad5a1e5b115b5b001e5addeaa1e0b1349f0010e5a14eaa0b0b5ad1e0b1e1ab3c3cab1aa2e149af5eaa348f13eaa32abb507750508a2e2a331a2e71a71e1a5a5e2a3e33cdadad2a4e71b71b772a2a2e71b71b75a7ab5ada75a2e8a1a432e00e31e01e1a00e2a30d303e302a2a03e2a2e02e2a2e00e2a1e401e2a08a8a1a2a0e8a113a2e73a71a1a5a5a3a3e8a6e18a8a448a48a4e40e8a2e475a5a1e4aa2e8a1e700770e02e70e070707075008a8a4e78a002b3e700773c73c77ab7ab007717177aa7aa0e754e75b06e76e8a331e2a32e8a6e14e5457f0cee59e8a332e2a0e32e2aab8a8a4e1aa0e5457f456f3e55b456f9e56e8a331e2a32e8a6e18a5e59afe7e13e5dde5,0xaa0e10b0b13b6f15a5aaa0e12eaa4775ebf9c5aaa113a1aaaa15a9caa14abf1448aaa1aa15eff5eafdadad9cda5f2f5e1f1eda4aafda0e9c1eda5f0f8a8ada5a1e9c0eda5eef0eda5e9f3eda3d9c0eda3e4da44da43eda4da4da0e434da445edf0e45e8f2eda435ad4412e411daa2e148a8a12e5a1aa15ecf0e15e7f4e144dad4412e4ab3c3c4111e42e1aa1e4be1474d1e3d2e3d31e1d115e0f5e108ee55b01ee50d0d1edad2edadda1e1dce15b5b0bee15b5a30fe1aa4a8f105daf2a07fe0b30fed30fe0b0b5e1f0e0b30fe30fe55df4a7f261f0b30fe30fe0b5a5a2e0bda0b30fe30fe0b0bd30fe1e0b31b1b1e0b3d30fe5a5a5e3f5a05a0030fe30fe004a6f0030fe0e03b3f02bcf0e5a5dff2a2a01eda5a5a1e03305ddf00b0b5ad14a5faa1e0b15a5a11d2e0b2a2aaa1aa2a5aaadada5aaaaa6e1aa5ad1e4aaaa411e5ad3e15defaa10eaa1e15ccf1aa2e00b0b1c0b0b0e5a0b0bab0b5a5ad0b1eaa10b2eaad0e5a00b0b555cf4a4f260f3e0b0eaa0b0b5ad1aa1aaaa114a3f12e0b1e1ab3c3c0b0e14eaa0e0b00114eaa1e0aa8aaa1cda5d9f2edaabddada5d6f1e172fe1e1aa72fe115cefda4e15bd0e14a2f9e15dfe2ad9c5aaa1100b07fe2a5a9c1aa4a1f10da8adad1e5ad9c9cdadaab9c9cd9cda5d3f0eda5a5cdf9c9c3eda4a0f3eda9c9cdada5a5a42a4d5a5ad9c0e5a0eda5e4da3e4da44eda45a5a12a1d0e,0x4410e5a10eaa60cfaa441414563f1d410e5a1aaaafe4eaa774411e41410e410e5a1aaaaaafeaa1e1aaaa41410e410e5a1aa13eaa40b0bd1e5ad2e5ad5a40b0bd4d44b9f441e5a5f6faaaad6e5aaaaaaafeaaaa1e0b3bef440b1e5a1eaa610f1eaa5ad4411487fe1e41e5a1440e5a0e48c45b5f1e41e5a0eaadaa13eaa10eaa775ad1aaaad14b8faaaadaa7713bdf15a5aaa3e78a8a1d4410e5a1aa12eaa0b0b5ad1e0b3bbf440b1e5a1aad0e5a1aa564f4b7f5eaadaa11e0b3bcf0b5a5a0eaa12eaa5a2a67fe1414605f602f14144b6f145fef5faf2a2ad2a65fe0b0b0e8a5f2f0b5d3f0b0e2a0e0b604f0b601f0b0e2a0b8a8adada55ff4b5f0b7d3fe0b0b5fdf0b35f9f0b1b0e0b2a2a4e0b38a8a2a2a5a5a68fe2a5a2a2a1e45a2e2a44005a0e2a2e42a1e45a5a5fcf5a35f8f5a05a5a2bff29cf5a5a35f5f4e5ad5a5eaa0e180fe3e11eaa08ee1aa9e140b4d2e5ad0b5a5a2a603f5a600f2e5a2e198fe1e15f6f5a8e10b0b4410e5a2e1d0e1d0e14d5ad44d7e429bfaaaa48a410e43c4abaa3e45445b5b0e42b3b5f42b08a010d0e5ad0e5a00ab05a00daa03eaa02e5a05005b3e0aad002b2bef0eaa474d1e3d2e3d314eaa113eaa08ee5d7e55eaa08c0d1e5ad2e5ad5a1e5b0d5b5b001e5ad2eaa5f1f6e5aaaaa5b1eaa0b0b8c8c13b7f0010e5a11eaa2bdf1eaa0b0b5ad1e13b5f000b1e5a1aa1aaaa112eaa114b1f3e,0xb001418e413e07e1d0a0ad1e3d2e3d31e1a9fe115e2f5e14e54cef10ee52b2bd0a0ad1edad2edadda1e1606f2e15cff0eda0cee14cdf01ee17e8a443c43c44ab4ab8a6e44ccf0e45445b0e43c9f43c7f442baaaa7e8a3c03c00ab0ab008a4eaa3e04cbf00d002b3c8f0aaaa8a8a5a2a0e74caf1e8a3c7f007ab3c3cab1eaa3e8a3eaa1e8a008a8a1e14c9f02e11caaaa011abab00e3c008e12b7e8ada2adada2e2aab8a8a5e14c8f4c7f2e15bd7e12a0e42a2a42a2a2e44c3f1e43c5f40e2a41e2a40e5a6e41d144dd4148a8a0e41e8a628f2a5ad3e2a8a67fe626f622f1472fe48a5b7f59af569f4c2f4c1ff7fe4dd1dd4161ff61af8a3fcf3c4f2f5f37df1d18a8a2e2a3e5a1e2adb568f74c0fdb73e5a1e2a3c3f72f4f71e5a4e2a00ee5a1e8a5a5a8ad2e2a8a65fe8a625f5a621f5a0e2a5a1e8a5b6f8a599f567f7cafe458f71e2a5a61ef7619f614f5a1e8a3fbf8a3c2f0b2f3f0b2e2a1e0b5a0e8a42a2adda5a5a2e42a2ada4566fda4bcf4da3e5a437f2a2ada3c1f44da4e5ad2e5a2ade5a7e2a5a0e2a68fe2a0e45a7e2a4565f44bbf443e2a5a61df4618f45a1e2a3c0f442dbf1e2a5a612f60ef1e5a4d5ad44603f6e4615f0e460df5a5a48a413e5a44d0e4d44113bbf4112a472fe4d0e5ad0e5a442a45a44600f1e42e5a4563f414b9f2e461cf44aaaad441611f0eaa474d1e5ad2e5ad5a12eaad3eaa0e713bff,0xf7e2a3c00ee2a0b66fe2a2a653f2a2a651f2a59ff56df4e1f4e0f45ff438f2a3cff2fcf2a2a440b0b64af645f2a66fe2e2adada2ad2a13a3a0e1df1feddd110b0b166fe1e8ad1e8a650f2adad3e2a59ef56cf4dff4def45ef3a1d1dd3a13cef2fbf37ef1d10e8a67fe0e0b10b1649f644f1e2a4eda4ddf7eda1e5aceda1a1e2a1eda5e2a1e1a5ad2e2a0edad2e2a1e759df56bf74dcf45df70e2a2e73cdf72faf77e2a65fe0b0bda0bda0e2a1eda7f5fedada643fda7d2a2ad4eda4d9f7eda1e5aceda1add3eda5a2a8eda1e1a5a7e2ada2e2ada59cf56afda4d8f45cfda6e2ada3ccfda2f8fda5e2a68fe2a64dfda64bfda2e2a2eda647fdada642fdada1e0bdad1e0b112a5a5a0b14d7f1e1d0b4e10b0b111e0b2e1641f113e0b110b0b2eda2a0bdadad2e14d6f2e13e0b2eda11646f1e1d0a0ad1edad2edadda4e14d5f06ee1a9fe2e1dce1d0a0ad1edad2edadda02ee14d4f9e1606f11d6eda8e163ff4dbfe0b063cf638f2a5aaa11aa1d1aaaa05a2a67fe1aa1aa4d2f13a0b0baa1aa163bf637fd2adadad2a2adada65fe2adada0bda0b1e2ada4d1f1eda2a2a1eda0a1e0bda0bda0e2a3eda363af0eda636fda0a32a2ada2a2adada68fe2adada5e3fda5d0f1e2ada4d0f2a2a5eda0e2ada63df00da0e2a3eda3639f0eda635fdada31e0bdad1e0b12e0b11ab3c3c0e0b3e14cff3e15b0b7e13e0b110b0b3c03c00ab0a,0x2a01e2a573ff0fe2a2a673f2a5dfe0e2a0e5dfe2a2a07fe2a5a5a2adada1a2a2a332a2ad02a332ad2a3c3c2a0e04af2a3c2a2a000e2a0da01a005a05a2a2a3e0d0032a2a668f014ff2a14ff014ff14ff002a2a0e02a2a650f628f1a5a1a5a5a3f572f4eef4edf466f03d3dd033d4f304f380f3d32a2a672f671f0e07fe1e2a5e07fe64fed2a2add0e3c04afdd0e2a64ff64efdada2adada627f5ada5ada5ada5ada5a5bdf32a2a335a2f571f34ecf465f3d3d1eda343af32a2a333d3f3303f3dd3dd1eda30e3c2a0e02a2a02e2a004e8f002a03d2f00e2a0e0d2a1e42e0d300dd0e02a2a0e02a2ae0fe1e2a1e07fe5e2ada5ada5a2a2a5a1f570fddfe4e6f462f0dd3dd032a2a3d1f300f37ff3d33e2ad4e2a5f3f5e4f5d5f5d1f1e2a5a0f56ff547f4e5f461f441f274f262f209f1e9f439f2e2a3d0f333f2fff2dcf2c8f2c0f2a2f28c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 774 [0x23541763f07d828bd54107663f2354107f1dd835417008d83541f87008d835191707e8d8341707d831841707dbd8341707d8330d41707a8d8341707d83584170738d8541707d8285417073a3541063a35417073ad8354107d823184707d8228547073a235406d823541f8008d82354087008d82318417008d8235847073a2354107a9b3d235417b3d23540817e8b3d234107b3d23184107a8b3d234107b3d2358410738b3d254107b3d22854107b3d23547071bd235106b3d1bd235107d82463f5410783d2318410783d2358410783d2285410778d8231840778d8228540778b3d23540778d82358407d827935410089ad825410788d8318410788d8358410788d8285410748623ac10748623a1d107ec23510648ec23510748ec62351008d92351066d923510748d9235107486d92351008a94862351762e6d5106629dd51066d3e3510663cd35106602e235107fdd62510662f5d510683e623510762350813c748623508174862350810080b62308107623b908107f9d623508100872d6235081008623508128d0086215d35081008a4d62350810086963510669635081076962350810086351e906635081e9076235081e9008683d23508100890d62350810080ad62350810086235150d07623508150d0082cd623508100848e8623107e86230810762343d106486231810762318081076862310648a8623107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 1659 2325 [0xd515fd379f6adf378f39df72bdd06fe06fe3d514f5d3defd2b2a1c06fe2a07fedd13af01153fe18a18a69af68ff3cd150fab150fabdab674f660f654f62af1aa1aa00fe4e06fe57df50af41ff3fff378f00fe372f2def150f150f2caf290f06fe06fe2a1c2b07fe2add06fe06fe513fd06fe3ddf378f6a3f3d512f5d2bd2cdf3f0f00fe6cfe0e2a95fe2a2a5a9f57af508f507f46ff43cf2a3dbf317f3e2a0e4ffe2a95fe2a2a5a1a1a5a31a1a0e3df3feddd30e4ffe1e2a3c95fe1e2ad1e2a1a5a1a5a5a8f579f506f505f46ef1a3d3dd1a33daf316f382f3d33e2a0e07fe2a2a2e07fe3c9e2a3c5e2ada5ada5a6e2a35a7f578f3503f46df32e2a1eda30e2a33d9f3314f30e2a1eda30e3c0e2a6afe2a2a68ef68df0e2a653f2a63ff0e2a5b9f5a6f577fe7fefffe46bf2a3fef3d8f311f2e2a6afe2e2a71fe71fe2a64feab5adada5a31b1b3d3df2feddd36afe1e8ad1e2a68cf68bf0e2a07fe07fe3e2a8a8ada5ada5a5a5f576f4ffff8fe46af1bdd3dd1b33d7f310f381f3d32a2a8a8add2a2add652f63ef2a2a629f60bf5f4f5e6f5d7f5d2f5bef2a2a5b8f5a4f575f549f4fcf468f442f275f263f20af1eaf43bf2a2a3fdf3d6f335f30df2ddf2c9f2c1f2a3f28ef0eab71fe670f2a2a5dfe5dfe0eabdddddddddddddd2a0e0651f4004f0f003d5f02a2a64fe4ffe04ffe4ffe007fe0e05a1a1a1e00e300dd002a2a0,0xa2e73e3f0071e5a4eaa1e8a678f2a0e7520f8a8a003e8a11001ab3c3cabaa11aaac00ac1e0d8ad8a8a1e06e0f2a1e06d0f01e8a006dff6def0088fe006cef0affe08a8a001c1c2e00e2a95fe6afe4ffe2a66fe463fefbfe02a2a07fedd6dff2a2ad4ffed2a2a658f62ff1a5a1a5a5acf57ff51bf50cf474f1a36cdf36bdf6bcf1a33e2f31df6b4f36a8f32a2a672f671f07fe2e2a0e07fe6def1e2ad2a2ae0fe2a2a68cf68bf2a07fe07fe0e2a9c6d9f9c6d7f2a2a5abf57ef51af50bf473f6d3f6ccf6cbf6c3f6bbf6baf6b8f6b6f2a2a3e1f31cf6b3f6aff6a7f6a5f1e2a1a9c6d8f3a519f13a40baadddd5add4518f6caf412a07feaa07fe2a1a9c3a6d6f517f13a5ad4d5cbf605f1516f6c9f4dd1adbb6c2f0596f75dd06fe06fefbfe776cfe1e3693f2e3664f31e162ef6e109ee55b04ee56cef4b4bddd4b4b69df692f677f663f3d34b3dd4b657f62df1d1d3e0f31bf6b2f56a6f5d3efe1c1c472f06fe06fea4fedddd1c1c3d5aaf472fda4fe52a1c02a07fedd1e5b46c406fe50e5b4469cf0e6c691f6c2e5b6c676f1a44662f6c656f3a43a62cf6e43a43a4420f6c6c400f5b00fe5b373f442dff6c1a1a6c43a3a446c6c43efe6c1cbb1c446cfea4fe6cfe6c6c69bf690fdd675f661fdd1a6c1add6c655f62bf3a43a4d12ef3dff31af379f6aef06fe6a4fbbbb507fe2a1adbbbb0d6b5f12ef3d471f5d05b3f06cfed,0x60e0cb00774a4a14a4a0e14a2e1d4a1ca112a0e02a2a02e2a00530f003e8f00e2a0e03c2a1e42e0fefe6f3f006eaf6e7f002a0e04ffe64fe0065ef40052ff003e7f02a2a07fe01e2a05a1a1a1e00e3006e9f6e6f0e070c3fe1e3699f2e3eafe31e1632f6e14e552af0cee52b2bc4fe0e06a2f698f00eefe40052ef003e6f09b9bc3fe0e0dc4fe00e30e4112e009fe6e5f052df3e6f017fe09bd306e5f2b09fe09fedc06e1f6a1f0edc697fdc67cf52fe00666fdc65cf640fdcdc631f2e4dc52fe52fe40dc05baf0583f0529f0e052fe0dc1e4ddcdc390fa8fe002e1fdc52fe52fedc4dddd409fe09fe00e09fe6a0f696f67bf665f65bf630f582f528f00fedcdc4dfe1001dc52fe52fedc411d1aa4d09fe009fe09fe421fdcdc401fa8fe002e1fdc52fe52fedc42c4f2a4f409fe09fe00dc0e069ff695f0065af40052cf003e5f0d4006e1f0e0ddc00d52fe2e42e02b6e5f052bf17fe0d43e5f0dd2bd3e08a8a4e04e8a6e4f08a6e2a5a5a1e2a5a1aeaa1e74581f7525f471e5a0eaa2e73e4f4471e5a4eaa6e2adada2e2a1e1aade1524f0cee16e8a331e2a32e8a6e14e55b0fee59e8a67af2e2a2e8a2e43a43a42e5b59e5b1e8a387f4472a1a1a743a3a48a8a5b1e8a679f2a0e7523f1e8a00fe117ab3c3c7aa1177e8a386f71e8a6e2adada2e2a4e1522f04ee1aa04ee16e2a5a5a1e2a5a1aeaa1e70580f7521f071e5a2ea,0x313001d363d6d300d60e31d14a1d2e4a2e14a14ad0d2e013306330d4a0d100d0d010af10af0300d05ddd0300d0600d2e4a3e050e0360014050502e5050505055e01b1b331b1b73771b1e73708f1b0e30e40e74413e41707f40e15e3d35e1d6e101ee5d7704e30d1e101e533640190f0e05053cbfe5440f0701f059efe7d6dcbfe639efe43ff700f00dcbfe0e7a447a32e043ef0e30036fff01e30030e070d2e3d0e300d03141e105052e00e510af10af0e543df500505050528a8a09e5fbcbcb0caca00eea5e0555e03e60e060200e20028e01c1c0e07c21e7c5e30e7c23b320e32e291e30e7c3fbcbfbcb627233d0e26fdf225e70e68a8a26fcf3b28a8a36e2938a8a300efa4e32e03b302e391a1a01e32301e3cb00e202e23e022e06fbf3b00eab6e22e0721122d0efa26e78a8a20e1aaaa13e20e1220e1caeacaea40e24214e4221448a8a26faf120e8a219a999a1eaeaca18a8a10e00e700140e01e52e05527023b0e2d3b3b300d21e1d6e110ee52e2b00e200e24e51e0223300e12e0ac507700110e01e10010102e10101010ca00663662e21e32661e35e20e32232e21e32661e35e20e30efa23e10e218b2e19a991caeaea0e130e62e7334e636cb667713e415e4ca4477142e5ce0d67a4660e3001e30030e00e31e0cb0061140e05054c66e010102e1010100d40e100ca31e63776331e62e3cb33d60e7a4a660e0600d,0x1e51e03e7cb0cb00fb0fb0014ea0ea00ca0ca7e57700110e01e10010102e10101010ca007700146e52e01e5fbcbcbfbcaeaeaca1e54a710f634a1190f364a70ff0e07a7a725f1e014a70ef0e00e50e37a7a71cf71af70df31a0e363d3d61e369efed36d2e671ff71bf719f70cf0e69efe0e60e07a7a4a70bf0e00e3d3033e0d600e671ef4a6670af2e060e37a7a4a718f0e00e3d36f6f030363e06d6300e6d0fe4a66717f2e060e122f7a7ad7ad7ad716f709f13a0e14a2e13e9bdd1e9b10e9b715f1e49b9b060631]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 806 [0x541008b5d2354087008b5d23184170082b7d3540870082b7d35191072b7d3184170082b7d330d4107ba2354087008ba2318417008240e3541075923540870085923519107592318417008592358470759382541700823541dc700897d354170723541740d00823540876a00823184176a00887d354170728935408700828935191072893184170082893584707382895417008da23541700823541863f072354e0d7072354e0d170082354b2d7072ddd54170727dd5417074849235470084923540870084923184170084923584170084922854170084ae2354107fb23541700848783547077835408707e8783417077831841707a878341707783584170738785417077828541707093517068823184707882285470723549b7078823541f80088823540870088823184170088823584707235419b70082ea5417072ca5417072cc2f354107d82e6d54107d83cd354107d82f5d54107e3e2354107d83541e90748e8d82341008d82343d410748d823184100868d8234107d823984107c8d82341074838d8254100838d825408100838d8218410738d825841078e2f2354107d822854081008e8d82284107d8228184107a8d82284107d82285841074bd82854107d828f9541072f2f2285410722852e54107d822831841008d83f9541072352e5410759d8231841008d823541dc008218e354107dad823541008d83e2d54107,0x382285417738228541700814d2354107f1db5d23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 1832 1923 [0xe051e04c61e0733f4222e061a0227c8b7c77c8b31e7c630e7c7a7a6633726f60e30e7c9a9a662e39aebeb39ebeb0e3735f732f668b73638bd6731f730f72af1e6703f17af442f6fef9a9a0e617af3afe3afe62c6a6a63afe638e6331e67a31e7a72ff1e3721f0e380e39a0e348fe2e383d39880e3667c7cabfeb6fe720f702f7c441f29a9a26babfe1e7c28824bb6fe7c7c337c7c9a29a2732f8b7a7c7c7a8b7c7a7c1d28b8b3a8a8a1d77a7ad0e7c7a7a71ff0e7a6fdf27a7c7c0a7a28b7a4e7c1e70e7a0a20a27c7c1e7ad0fe0e7a2e7c26b7a4e7c0e7a7c7a7a0e7c0e7a28800e81e05ea051e05acac5fbcbcbfbca55ca5caca57a7c1428b8b28a8a11e7a71cf0e7a9cfe9cfe7c9a9a7adb2e7a0e9cfe0e7a0e7c7a9a99a91e7cd0e7c7a7a1e771bf1e772ef1e78b74e7c79772df0e77a7e49a9a7a42e7a3e4d7a47a7a49a99a97c7c47c7c0e47c7c3e47c0e41e7c441e7c4949a0e40e4a774411e4141e17e40e1ca1ca9cfed3e410e41e7a1122440b0b994a4aca1caca1774415e414142e1414140e19cfed44114ea1e41aa4147a49a10e41e7a1e4ca1ca0e17a372cf98899372bf97ad2e01140014410e0100e192e0caca07ad00110ea1e01e10cb0fb140014410ea00ca0ca5e0d0e6d728f36410085088ca1ad001400111a108a022e0ac02b0cb0fbcaea0eacaca4e0caeacaea64ca8531500ea4c62e011400e100caca,0x5528bd37d9a758f450f8b0e37a344ff6b338bfad8b1dfa9a44ef8b111e8b36b8b8b5e5b008e5fbcbcbfbcacad1e1ca1e533136144df114a12e079fe6ffe007bfe9b00749f9b2e067e06bb6bbbb4c64c0e67dfe81fe66194f0e6748f194f2e6d4c7a7a0e1adb1e7a1a747f7a2e1a60e1a61ad61b61b1b1a61b2e67efe82fe66187f187f0e6dcfe187f4e606000e1a4a7a0e01a745f7a2e1ad1ad1a1a01a063e9bd6d00e68ffe9b00e6cb1e0744f9b2e0dd110e1ad0e1ad1e13a743f10e3a4a2e3ad3a3a0e4d440edbd1e43a0e4ca1e4742f9b2e41e5bd060d60e5d1a61ad62e5b1ad661ad6d141d41e1a10161e1ad5d52e5b5600661a1a1e1537331b1b73771b0e369fe0e31b7302fe02fe4e30e4a0e74a4a14a4a0e18cfe0e71ca4a4e1bbbb55bbbb55bb0e7bbbb3e70ebb2e544af55334b4a449f81e7b88fa283a3fe7afebaba0ffe73af737f37da3feda3fe61b36bfe5cd739f736f600da3fe0e7a4a4a7a1e06dfe3073bf0cb03301a0738f4a2e0727bbbb24abbbb313235c3d14abb445f00a020d0e302e533d0e3000bfe0300d0314a2e11e02e5444f5507080d0e302e533d0e3006a030014a3e10e02e5443f55008b8b008b40555b0e055ac050cb0fb0eaea00caca5e054c0e615e46460e4642e60e44a4a67600741e061e0600770075e401e702e70909a440ca000e707700743e055b5b4e05500eac05fbcbcb0caeaea1,0xaeaea4a4aea4aff12fe7ad81b84aef94adf0b0b4a4a1a4a0111a1a4a1a4a3e11a51e1a00aaaa0e05055a0bd21b1b84acf2291e23a3e23a33a23a33a2fb33afb7e5b4abf4a4a5a7ad8984aaf76df1ad4a4a14a03a3a8a3a25e13acb3afb00eaea1e3a0e14a9f1100caeacaeaa7fe4a8f8ba0ffebb0b0b000b0b11000e7a10e00b0b7702e1508fe7a03b3b30011e055a0bda7fea7fe6a94a7f6a1b1b95cd765f1b00da7fe7a7a769f3e9b4aa7fea7fe1e04a6f9b0e0766f06a000e7a01a4a4a2e00a192d4a5f0a1dd1e1ba1a13a0b1184a1caa0b9835cd4a8ca14a4f0a00e300e53d1e014acaca0e00e510fe2274a24a1ccc135cfa214aea24a2f20ffebabb4a1f1b81b5a5a7ad5cd8891b762f4a0f0e053d1e014aea1e00e576fe75ef149ff0b0b4a4a7a4a4a001e0b774a4e7a334a00aaaa0e05055a0bd76fe76fe96a75df7b7a49ef44d76fe476fe75ff2e476fe76fe75cf1e9b461fe61fe3e449df9b40033aa192d149cf0e00b8daa0bd98d4aca849bf10010531503e7b558e7b332eba33ba7b7beacaeaca7e52e7bbb1e32e50e7b331ebabb33ba7b7b1e1bb50e62e5457f1e3150e35363ba35c650456f3e7b0e303e5057b7b0e3009a030014a1e10e02e59afe553e7b0e34a2e50e7b0e34a4a9a4a34a4a13e4a54a2e5454f553eba55ba3a2e50eba33a1eba3a33ba14a6e3a2e5453f0e1575bfcdfe8b1e5fdfebb5451f8b,0x11aa4a3e194a94a4a9a4a9a4e4a14a2e180fe11d4a5e14a0e140a424d0a11ad99a771f3a3a0a98fe0a44ead9bd44addbd4a4ad4e44b2f9b0e44a5b0ea2e4aac4a2b4acb4afbca2e4acaca00ca4a4b0f0e4a81a4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 782 [0xdb23408707db2340817008db231910623f0d417072330d41f807482330d47072330d4087072330d408170082330d191063bd234170795da8234107f1da823417008a82341f807a82341f8700848a8234707a9a823417008a823408707a82340817008a82319106a823191707239841707235c4106235c4170795d23584107235841f807235841f87008482358470723584087072358408170082358191062358191707c82341707f4d234106f4d234170795d38254107382541f807382541f87008483825470748382541700838254087073825408170083825191063825191707e8382417073821841707db3824170738230d41707a83824170738258417073826dd54107382541efd073823b54170083825412a70083823951707385b541707388c54170748382354700838235408700838231841700838235841700826dd35410723b354170082393517075b354170766d23541f8766d23519107235418f2f0723544bd70723542bd70723541963f074ed23547072354a7d7072354a7d1700895d22854107f1d22854177228541f86228541f807228541f877228541f87008482285470722854087072285408170082285191062285191707e8228417072281841707db2284170722830d41707a822841707228584170714d22854107228541a8d072283541f872283540870082283519107228318417008]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 1913 2629 [0x4a79df1baba798fdb793ffabadbba4c4f8a2e4a7b7b4a4a7b2e47b7b4c3f7b47b4a8a5e4a14a4a11e7bd4a4a770e7b797f7b7b78bfbadba7b6efe77ef77cf7bfdfe81fe8b117b7b4c2f7bf7febafa4a7ba79bffaba785fbadbba81fe4c1f4ba4d9b19b19b441795fbaba7a792fba784f7a44780fba0e7a1e14e9bdbdb7a7a441410e411aa11aa141410e414d744dd44d4426fe9b9bdb791f78afdbdb44787fdbdb4419e426fe26fe9b40ebadbdbdbadbbaba770ebadbdbddbbaba6edb71cf0edb4c0fbadb0eba1edb9dbbabadb2ebadbadbaba774ebadd0ebadd3ebad1eba74fe77df977af9ba758f82fe8b82fe771bf7babacafeba458fbaba4adba4a4adfa4a4ad4a4a5a9b9b4a4ad9b9b3a4edb0e4a0edb4bef9bdbddb9adbdb4a4a0eba44dba4baba44ba9b9b44d40eba9dbdb441a2e41a1a5e44bdf9b4db9a9adbdbdfa4a4ad4a4a5a9b9bdbdbd9b9b1a4edb0e4a0edb4bcf9bdbddbddbdb4adb0eba44dba4baba44ba9b9b44d42ebad4ba4baba4e4baba5e44bbf9b44addbd4a4a771f4e44baf9b0e44a9a9a4a4a113e4aaa4a14a94a9a1e44aca4a9a9a4a4aeaea4a4ad4a4aaa9b9b4a4ad9b9bdbd94a94a4a9a4a9a4a4a1a3e9b4a1a1a3e44b9f9b444a2242ea4e82828283e20ea24e42882008a6efe773fbb4b6f0b0b4a4a114a4a12e4a2e14a14a12e4a2e7a330e4a3e105050b88a0bd874fe8989772f1b1b94b5f,0xad0e3a0e14d5f11d4fe110e3a11d1e122dd110e1ad0e1ad1a110e1a2e1d1141a1a0e1d1d12e1a117adf9bdbfe0a07a9f9b7a5f016efe4d2f0abb7a8f1c7a4fbbd0a7ad274fe82824d1f0a1b1b27a7f02fe7a3f1b5a7a7a9b8282769f75ff4d0f7abf0027aaf07a6f9b7a2f01e0a1ad11778f0e0a3a3a5b0ca2e1ac13a0e13a3acb3afb3a3a6e10ea0ea0a14c6d0a0e14cff053a2a3a2dd551ad5a1a1a3a3a2a0e1ad3a775f3aaa3a3a01fe0e3a768f3a01fe3a4e51e3a4e54cef5522dd553a53d3a3a3d3ad4fe3a3aea3a3a767f1e3a0e54cef1e5223e42200221ffe2200774a4a7a0e4a0e7a2e4a0e7a508fe7a4a3b3b34a4a26fe4a4a50051e80e488440e8cb8844fb884888e41e7b1e47b7b1e47b6e44ccf9b47b0e07b7b07b7b1e07b7b1e07b0e9b5e04cbf9b01e24e10e2cb1e2fb0e1a1e28e17b0e07b7b0014a12e04c9f101c056e051e7b113a17b7b0e1aba7b7b0e3a2e14c8f0e1ba1faba1aba35c3a4c7f224220e41ffe2442d120eaa229a229924e424a4a0e7bdbdb79afdb7b78df1edb9adbdb4a4a3edb0e4a0edb4c6f7bdb1ffedb1e7bdb3a3a27b425e1ffed0e2d2786ffa44781f2fa2fa2ea22ea21e420e1ffe3e27b421e40e1ffe445bf1ffe2fa420e41e27b7b228e7b796f227b7b794f2291e29a0efa5e27b7b221e7b45af0e7b0e479df1ffe9b9b44799f9b9b78cfdbdb44788f0edbdde44c5f9b4db0eba,0xaba7cefba7bfe8bbaba4e1fba45ff4a4a0a0a7bffba7b9f7b4fba7ffe1eba1dbabad1dd1bafa7ffeba7daf7d4ffaba7cafba7bfe4e0f13a3a11baba1a13a0e7b7ffe777b7d6f7b7b7cdfbadba7dfe8b117b7b4dff7b45ef7b6efe0a0a7bef7b7b8f7b3fd7ba7d9ffaba7c9fba1aba7dfe4defd77d9e7a7d3f2e7a7c5f7a05ee126fe03ee13a73addd1129fe29fe11a7d2f7a1a1a3a3a7cbf0e1a7c4f0e3a1e129fe29fe114a6e13eba7a7aba1a1e7a1aba0e1a7a7a0e1a4ddfba1aba6e1a0eba1e1a91ababa1a1e7bd7bd7b7b772e7bdd0ebadd2eba2dbaba7b7efe8b7efe771ff77b7b4dcf7b45dfbaba7b74fe0a20a27bdf7b7b7f7b2f1aba1afadd7a7a5a1a3e7a0e1a7a7a0e1a4dbf7a1a4a6e1ad1a1eba1a3eba7a7a0eba3a3ad3a0eba90e1aba1e3a71ef0e3a4dafba3a4a6e1a3a3a1aba1afadd7a7a5a1a3e7a0e1a7a7a0e1a4d9f7a1a4a6e1add0e1ad1a1aba1a3eba7a7a2ebadd2eba1e7aba8ffe6b8ffe7ad0fe7ababa4d8fba45cf4a4a7c3f27c2f27c1f7c0f7bcf0eba7b6f7b1f1e0a1ad1e0a2e1aa13a0e13a3a0a3a0a3e1778f0a110a0e3a0e13e0a11aa1a1e11e0a91e1a9a0e1ad1a0e12e0a17bbf12e1a110a1eb6ad14d7f3a1ea0a7aff0aea0aea0a1eb6a1abad3a14d6f0aea7baf7b5f3a2a3a2dd111adeb1a1a3a3a2a0e1ad01fe3a3e10e3a2e14d5f11775f2e1d3a0e1d1e17aef1122dd110e1ad0e1,0xfe339ad9a8ba7fcf7f5f82afedbabad36fe7c8f7c7f1a1a783f898933b0fe48feb0fe3721f336fe36fe4ecf36fe465fdd04b0d5e5ffed1a4b1add33003e5ffe7c6f1a4a1a782f2e4a1e5ffe1ad1ad1a1a0303753f0e06f6f30e5ffe334ebf5ffe464f30303030304b0d0d05ffe5ffe9b9b00d9b9b1adcb1a1a0e01a1a9b3e1a753f5e04eaf9b02202e20020e0d3b00eab00d2e25e04eba7ecf1eba323ebafa0eba781f2e29baba0e01eba463f4ababa4a4ababa7eef7ebf7e4f35c4a4e9fba2e0baba02eba1e04e8fba0ba0ba1e0dba00eba4a4a0d1e0baba4a4ad4bba7edfbaba7eaf1eba7e3fba18fe2eba4a4ababa6633babaddfeba462f04b2a7eff7e9f7e6f1cfe35c64e6f4aba4ad9b7a9b7a9b4a4a7a7e8f2e08fe7a2e08fe7a7c5f7a4a7a780f2e4a0e7a4a1e08fe7a4a07a07a2e0ab7a0ab7a07a07a4404a0ba0d0d00ab1e9b7e7f08fe7a008fe008fe7c4f4e9b08fe08fe5e05c9b02ebadbadbabadbadc6fe4b2ebadd2eba828276af760fadfe6badfec6fe720f702fbaba4e5fba461f4eba330eba30eba4aba4ad9e7a77ff2e4a5e3751f7e34e4f4e3d2e3cb00ee30ba0d0d1e36e7a4e4a751f0e02e34e3f33d3cb0300e3221a23a3a4e23a73a113a0eaa3a3a9a9a3a0e91e3aeacacaea0e27b23e7b0e291e29a0efa227b21e7b460f1ffe7e21ababa7e1f1baba7d8ffaba1aba4e2f4a0ebadba7d7fbaba7d5fb,0xbaba1cfe5c34ad4ad6e7a3a4a3a78af2e4a1e3b01ee5b81df1e3b3b1fe5e3b1a1a3a3a31e5b1bdba1b1bd81bdd332ea5fe1b1bd1ba5fe3325fe1bd1b1b5c1b82afe5cda5fe7ccf789f81b1b93e1b723f0e1b4f7fa5fe1bd1b1e029a0227aab2818f1e2cb1e2fb22fa0e2788f5e25e5b9a2e0baba02eba1e04f6f9b0bb09a9e0babb00bb4bbbbbbababbba18fe2eba3ebb4f5fbabb04bba819ffa1cfeba35c64f4f4aba4ad9b7a9b7a9b4a4a7a817f2e08fe3b6e08fe7cbf1a4a1a787f2e4a1a4a1a4a1e08fe1a1a05ee5b0eba1a1adba1ababa1a4b0eba1a1ad1a0eba5e1a722f0e1a4f3fba1a0eba1e1acb1ababa0e1afafa00fa1a0fafa0e03b3b00eab2e1a0e0d1a00e4a4b80ff4a4f2f80cf4bfa1cfe4a4a1a3803f1e0fa9a0fa0e145f0efa786f3efa00fa30fa145f467f80bf0efa27fcf1efacb2cb224a4a9a4a31cfe145f80ef4a4f1f80af7f8f7f5f39aba2e07caf9b1e04f0f9b075fe24fe024fe1cfe037e0ba04b811ff0fe809f4bd1cfe4a1a32afebaba00dd1cfe80df7c9f785f66331cfe1cfe4eef1cfe466f808fdefe0ffe0ffe18fe7f7f0ffeba20fe20fe18fe0d2a810f64edf806f7fefba5c34ad4ad6e7a1a4a1a784f2e4a1e3b1a31a31a31a31a331a330e1a3805f1e3b3b1fe2e3b1e1a2e31ad1ad0d00ab1a7a1a4a1e1a2e00e1a03fe7a1a804f1a7f6f1a1a01a89abadbad8d75fedddd334e36fedd36,0xbaba00bbdbbbb7cdf78bf3ebb4f9f1bdfbb81ef0ffe0eba18fe0d195f822f4c4f8f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 792 [0x82ca54107882ca54081008882ca184107882ca58410788233d541078878ca541072ca5419b072ca5410b6d72ca05d410623589d106204e541707239e54170723541f8c0d008a6d2341f80723f3d41f80745d2354f87008a6d2341f8700823f3d41f87008f1d48235477482354f877482354f87008482355a7074823ac47074823a1d47074861d354707484c3547074823541f872355a170761d35417072354101d072354101d70082e6d54170729dd54170723541f83c7fdd25417072f5d541707dae3541707235408f87008bb2354707bb23540807bb23540870080b2340870723b9408707f9d235408700872d2354087008235408728d008215d35408700869235408700883d23540870084823540877482354087008bb2354107bb235417008bb23540810080b234081700823b9408170084823519107a92351910723519103c72351908107a63f235191072351910b93f7f1d23519107235191f8074823519707a92351917008235190870723519081700895de8234107e82341f807e82341f8700848e823470748e823417008e823408707e82340817008e82319106e82319170723aed417072343d4170795d23184107231841f807231841f8700848231847074823184170082318408707231840817008231819106231819170799234106992341707682341707f1ddb234107db2341f80748db234707a9db23417008,0x2ca541092d77]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2086 2259 [0x46cf221b7b7b849f37b7b840f833f231b793f502f0ebad0eba83ffbaba83df832f2eba7d5fba7adf0eba75bf6ffe8bbabae7feba46bf0eba92fe1eba3dbaba75fe3dd38a292fe8a842f83cfba82cfba7d4f6ffefffe8a1b1b3d02fe5c36fed1b0eba92fe77ba83efbaba83bf831f0eba18fe2eba6633baba4fffba46afbabad7ba841f83af682bfba35c6f8fed77d1e702fe702fe1e7a82af7e08fe77d3f7a77792f0b7a0b7a0b2e7a0b7a0b1e71b71b77ab77ab71b71b1e7a71b0b1bddd7a7a0e02fe7a08fe830f1b3e08fe829f0e08fe7d2f791f7a1b1b0b1e1b725f1b1b0e02fe1b08fe1bddbabadd5e25fe7d1f7acfbaba790f779f76ef76cf763f761f1e25fe1bba1b75af1b73ff20fe704f0e25fe1b469f25fe1b264f1b1edfcb81cfba1b146f146f20fe20fed0e20fe1e25fed25fedddd20fe1b20fe20fe1bba1bddd1b73ff0e25fe1b1bd1b25fe7d0f78ff770f1b1b76ff1e1b724f0e1b4fdf25fe1b1b32e20fe25fed1b20fed9a9addd9ffe1dfe2e2afedd2afe7cff78ef6a2c6a2c0e69ffe6703f2afe2afe4fcf2afe468f36fe31dfed1dfe5c5c66827fba01eba78dfba4a1e5b821fba146f3ebafaba3303eba99baebeb3ababa5b00bacbcbba0e20febacb1e0fa4c0fafa3b3c0efa78cf3efa5e5b820f1efafb1efacbfafa2fadba2e07cef9b1e04fbf9b081ff24febababb039e0ba823f4faf9adbb4a3a320fe,0x1c1c3e79b9b4e7073771e3b1e11e52b2b1e9b0e72b2b9b9b1e3b7708fe73b779b9b3b3b2e1d717713e52b703e780ffba74a79af74a1e7001c70e52e7508fe41fe73b3b377d4a70e174a50051e4a774a1c9b9b41fe102fe1850f840f3bd341fe308fed41fe80ef7eef7d8f4a799f798f4a14a14a5e5b72e9b84ff83ff007d7f9b0e044fe44fe9b01c058e05ba823fba0cd1c08fe1a4a17bb00771c1c84ef83efbbbbdd7d6f797f2ebb1e1c071c822f819f80df7edf1a08febb1c221a1a0eba0e2723b3b20eab4e1a2cb22fbfb22cb0e2ba23eba0e2796f4e2ba21eba470f0eba1e2cb2baba22baba857f3baba850fdb509fba21b31ebadba84ffbaba79fe8bbaba508fba46ff1eba0e24feba99fe1eba3dba3dd324febaba299feba852f79fe507fba24feba24fe0eba7a7a331a31eba99fe77ba84efbaba4c4c33baba506fba46ef1eba0e0ffeba18fed7ba851f4c505fba2ba18fe5c3d77d8e7a1a795f2e7a1e3b1a31a31a31a31a331a330e1a302fe3b3b84cf5e3b1e1a2e31a71addd7a7aab1a7a1adb4e1a7a7a0e1a03fe7a1a02fe1a84df1e1a3b1a1a84bf1a3eba330eba1a1ad1a0ebacb0e1a0eba7e1a727f0e1a504fba1a3eba332ebadd2eba1e30ebaeb9eb9dbdbbaba0e63726f63baba503fba46df7b0e282ef2e21e1b1e272d3b20eab22fb22cbcb3e21b1b1e27b23e7b0e2cb1e2fb2282df2e2794f4e27b21e7b,0x10ebaeb3a1eba0e1aba14a4e3a2e1524f1e10d3e0dba1e087ff021e03e7b007b01e100e7beb1a1a009a09a7e0522f104a1100ea09a9a00d7b07b7b007b9b9b00861f00e7b909009a09a0012e9b5e0521f9b07b0557b00e57b7b1e014a0e00e5ba0750ffeba79df51ff77bb0e7bbbb77bb0e751ef77551c2e7557868f7787bf4b3e751df778a8a1c2e78a8a04b7825f4b87cf878f651cfba0ffeddbaba24fe867fdd18fe859f7dcf79cf663318fe18fe51bf18fe474f808fdefe0ffedd0ffe2eba864fd4bba858fbaba7eafbabaddba18fe2eba872f871fbaba6686ff86cfbaba51afba473fbaba519f4add1cdbbd518fba0ffe0ffeba517fd75efd516f3d6bb5472fbaba0ffedd3d5471f0d0868f1e0867f864f1e088fe9b0e01c4e0baba799fe92fe24feba7ffe4a63febabbdbaba0ffedbb701e7812f4b7762e750ff1e7051c7552e75fbfb70ecb77caca70eea7ca50054a4b7824f4b814f7f0f6bb50ef1c1c15c34a1d0813f4b866f4b650df1c858fa28dd2a860f650cf806fdba5cd4b2a85ff7e9fd82bf3650bf71e9b0852f842f007daf4a1e01c0e055008a9b0508fe41fe03b3b30e4a111e05701e7811fba1e7001c1e7508fe41fe73b3b377d4a70e174a500577000e707003b3b030008fe041fe770014a4a00d4a4a74a4e0770e0770e1c51c1c851f841f810f7eff3bd341fe308fed41fe7d9f79bf14a14abb1c0505,0x33811d23e1ca217e50e0778074e31afe1afe776a1afe1afe7731afe2e11efe70e1d713e5d0e554af5587086e31e6a331e6a35e1dae105ee527026e3b0e284af3b3b1a007f4f25e17a1fae105ee53e7b447b9b9b4485df40e7b949449a49a441ae4538f9b43eba11ba3a2e10ebaeb3a1eba0e1aba114a7e3a2e1537f1e14ababa1efaba3ba4a0e2880f2ba32158f158fba0e27a0f3e21a1a2ba1a2158f477f820f221eba1e2ba23eba2818f22cb2282df2e279ff6e2ba21eba476f223888f4a536fbb7b1cdbdbba887f30ffe158f85cfdb535f1bba1b2baba886fdbaba85bf1a833f379ef534f00827f0ba3e0533f7b7e02e7b0bb7b7b1e0dd1e0532f9b8e00e7b857f849f24feba7e1f4a531f7b1c5ba2e0856f848f007e0f9b1e052ef9b086af050e05ba0885fba3e05ba2e0baba02eba1e0530fba0ba0ba1e0dba00eba4a4a0884f1e0ba2e024fe75fe007dff9b1e052ff9b00ffe033e0ba6e0855f847f007def9b1e052ef9b0869f2e0d070f6e0854f846f007ddf9b1e0d9b0e0bb6e0201e25e0ca2003e23e02a02086af55306e7a845f0e7a002a07a007f2f07a14a1e10e02e552af55220869f0e053844f1e07f1f0314a11e02e552af551e7b07b56e7bcbd2eba6815fba7b7beacaeaca60e7b667b7b527f7b475f63baba85af826fba35c6526f3e7b447b9b9b44862f40e7b949449a49a441ae4525f9b43eba11ba3a2e,0x551e0302e51e3006a03770014400d01140e055000e5539f0e50050d3d00140e12e016ef3e187701e105e308bfe100eea1e034afe4a54ef737fd80dfe233d4afe7a37788ef2e354df334afe4afe0e73736f2e34afe4afe33d4afe3397a0e3d4afe0e7a4a4afe4afe3e054cf3081afe1afe001e30d4afe094a0e04a4a774a4a14a4a2e154bf1188cffa1188bf70e4a2e1889f21ebebfa11ca4a111efe4a1e13d0014a1e52e0588af03e15d051e087082e50e831e86a8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 776 [0x22818410788a82284107882285841075de2285410729c541062289c541078829c541078822831841008239c5410788592318410088823541dc00888b0d354107882893184100888da235410088828bd5410788e878341078878318410788a87834107887835841078838785410788782854107887879354100888783541041d088809351068878093510788789a5410788787b54107783a354107883a35410788782318407887822854078878235408008887823184100888782358407882793541008889a25410748235419b7235419b3c7e823419b072318419b07b63f23419b072379e419b07a823419b072358419b073825419b072285419b07fee25419b0722ed5419b077823549b0778235419b008882358419b008887835419b00888217e54107887835410b6d0845d2318410745d2358410745d2285410723579d106882305d40810088822805d41078878305d41072305d419b078823d3d4081008882308d410788228d3d410788783d3d410723d3d419b0723d3d410b6d7482ea54107a92ea541072ea54103c72ea54081072ea1841062ea58410612e2541060a2ea541072ea541092d7782ea54107882ea54081008882ea184107882ea5841078822ed541078878ea541072ea5419b072ea5410b6d72ea05d4106482ca54107a92ca541072ca54103c72ca54081072ca1841062ca584106233d541060a2ca54107,0x882285408100888e8228410788]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2199 2416 [0x2e0bfe4e5a8abfae91e0bfe9903038a8f03738f035a5a3353ef303031e920a0a25e11e9d2e9d905ee1ca03ee12200e21001e12e01103e39900e10e0551e0302e51e3000bfe030a0a0010a0a00ca1e0a0e02e50d3d00d031411e01e1020a0a01e103e3990ca100e11e030bfe552f73afd2fa833d0bfe7a3778a2f2e3551f330bfe0bfe20a0a3739f2e30bfe0bfe33d0bfe336a7a0e3d0bfe0e7a4a0bfe0bfe3e0550f3025efe5efe0738f01e30d0bfe06a4a0e0774a4a14a4a2e154ff1120a0a4a4a2e18a0f210e9111efe4a0e13d0014a1e53e01e15d051e020a022e50e231e20bfe233211e2ea1e2ca2ca7e50e00a0a200a4e35efe5efe0a0a0bfe5efe5efe0a0a35efe11e0aca0a111e0a5e527026e31e0bfe2e3935e1dae107ee5801e80884a1e080e05500e3056a800e30e4aeaea050e0d005701e7ec1afe74a89bf74a770081e756a870e377220f4a70eea74a500577000e701e7303006a087700ea4a4a00d4a4a74a3e00e80e0780e16af1e0dfe831e86a8824a89af24aea4aea4a895f737f050516af53df87785e107f0e3d9e6a0e8899f6e6a1e80e73894f3736f3107f107f3353cf34e6a88301afe085e10cfd1e6a834e6a0e8898fae6a84a03030e0310cf10cf3353bf3030303034d74d2219b19b441eb0e2debebfa44d219b9b1e14e9b1e2441410e411d1153af141410e418800221001e12e01105e301eaea0e0,0x27722e10e2eb1e26a0efa27e188cf21ca22e10e2727725e792277d0efa23e105ee7debb4bbbb363d141bb177f2727721321dd4b7a4a559f089a73bfd283614a5bbd774a4a14a4a2e1558f1129a9a4a4a2e19a9a10e911ca4a111efe4a1e13614a588afd33d2e21e30e237b38bbf33abab0e36a23992339236a6a21e32202e21e020e08baf300eab00d209206a6a21e04a0e24a4a3e124a4a18b9f11aaaa0e19a9a10e911caca10eea1e127029e3d2e3d35e1dae105ee534b557fbabafa28774a4a14a4a2e1556f1129a9a4a4a2e197a18a0f4a11d4a1e1360014a1e53e0330e5d051e029a024e31e231e2fb2330e22e18a0f217e534b555f0ffed9afa0dfe331dfe1dfe73778b2f2e3554f0e3d8b0f8338aff73361fe2e31dfe8331dfed33993ebeb81e3774a4a14a4a2e1553f2e74a4a2e19a7a194a11d4a1e13d0014a1e53e0330e5d051e0fa4c0fa2e50efadfafa90efa9fb0efa2fafa11efa9fa97e50e077fa073e5979771dfe7377d739a9a0e177979775e5201e200e21e020e05500eaa050bfe200e900ca111e050a01e0a19fe5efe1e70021e0a50bfe20a0e90a0aca0a0a110a0aca50050a0a000e0a01e0a909000bfe020a0a0010a0a00ca1e0a3e00e20e00a20ecc1efa291e20bfe0e22ecc8aaf73af0505cc540f20a0a25e5a0e9d8e0bfe8acf9e93e20a0a38a9f3739f35a5a3353ff30e0bfe31e905efe025e5ad,0x8ef719f68cef7a4a0e7a32e0d3031e0718f00751f30d0e68e1f4a66008daf7a4e0753f60e0717f007ad7ad2e1122f14a2e1dd13a0e1716f8d4f0e1dd4a4a10e48d9f12e43e4ad4a4a715f44a614a8d8f8d3f36614a78d6f8d2f06061e7ad7a7a0e6d61e1d6e103ee55b01ee54c60014d771e63308d5f100e1005002e58d1f054c600d4a0d00d100114e08d0f004c600141e100114e08cff004c600d43e0d0d055d5010af10af30e6330d4a00d100553d0014a2e50e08bff58bef002e58b7f3558b1f3558a1f15588df10e053373777e1b74e3708f1b37716e474e1707f413189f015bf564c8aaf895f701fd189f1b615ff544f8caf77a38c9f7a6d8a9f894f700fd189f7a447a0e3000e31e08c3f3301a08a8f42e06fff00d114a543f028b2fa2828b8b57ad0014e0542f10d4a0e1020a0a0011aaaa021fe200e91e0caca008bfe3a0ca201e200e22e00e50e0555e05771e03e7000e74a1e00e24b28e4beb1e29297e31e4b2e34b4b30e2727722e70e291e26a228c7f2e26a1e29227e72e2727722e30e2eb1e29227e38b0f231e4b30e2727722e72322cb22d2e26a1e28c4f227e7221e0fa9a0fa2e30efaeb1efa9fa97e3d20e37e5f23e3230e24b26e4bd1e4b7fdf23e4b30e4b6a1e29294b4b330e4b38c3f73bf4b541f0e2727722e10e291e29a0efa27e121ca27e10e2727725e7922779a0efa211ea7ea77ca7ca7e70e27,0x7a4b569f7b27b7b2fa28f4f742fe8def2e7568f770e4b42fe1e7db2e799778f3f42fe1e79970e9a791e4bd0e4b7a7a778ddf2e7567f774b4b1e77b73e4b77d4b7799778f2f8eff1e77a4a4a2e7a566f7a7ad7a4a7afa9a9a4a4a1e7a4a90e4a8f1f4a0e7a4a77ff7a4a4b4b4a4b4b0e4a4b4b3e4565f4b40e4b0e4a0e4b4a782f4b4a90e4a8f0f1e44a774a4a14a4a0e1563f11ea9a9a4a4a2e19a9a10e9111efe4a0e141afe4d2e1efe441d1afe1afe7ad1afed7a44d1afe0e1efe0e11afe1afeea2e40e1efe11afe7a7a441418dcf0e46f5f10e1efe11562f1efe546f141410e4142fed4411afe1afe5e9b11afe7a7a415e9b11afe7a7a4e4561f9b5e41774a4a14a4a2e1560f2e74a4a2e18b8f7a118b3f7a11ca4a16f5f117a55ff8d9889938edf97ad4a4a0e12e4a1e1fbcbcb4a14a12e4a2e14a11e4a1e1ca0e4a0e155ef7e1d55df4bd38e9f6ad96a96a6a934b4a155cf80a0a889ca87ad0014a0014a4a11e0550e00a0a00aaaa00caca2e0d8e6f755bf6ad96a76dfd4a55af5315080a890a83a0a0a57700113e0545f1029a9a0011aaaa09a9a00e900caca00896f3a1e07a8def0e7a32e4c61e4c0e371af4c1e32e68e2f8ddf1e68dbf74e61b1b6d8a2f8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 773 [0x5810638092510666d092351070922851060922835107590923510709289351071cd09235107092351060e74878092350778092350807e878092310778092318107a8780923107780923581073878092510778092285107781cd09235100878092351060e080927935107092351041d7489a254107a99a2541079a254103c79a254081079a21841069a258410616d9a2541079a49254107e1d25410648789a25407789a2540807e8789a24107789a2184107a8789a24107789a258410778e1d25410778e3d2541079a279541079a2541041d79a0925106789a235408008789a2318410089a092351074827b54107a927b5410727b54103c727b540810727b18410627b584106254d54106487827b54077827b540807e87827b41077827b184107a87827b41077827b584107f2d7825410778254d541072797b5410727b541041d70927b510678237b540800878237b1841008237b541041d089a27b54107884c354107882e6d54107882f5d541078875e354107880b2340810088823b94081008235408101d008882354101d0088848e8234100888e8234081008882343d41078848231841008882318408100888682341072380d4106882380d4107a988a8234100888a82340810088823984107882358408100888c823410788235c410788483825410088838254081008883821841078838258410749d254106e63f2354107,0x92318106a809231060923]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2296 2745 [0x578f330e4b361fe2e361fe4b39930eeb1e390cf8fef577f74b4b33d27b7b2909f2828a8a390bf34b576f7b7b8908f28dd8fdf8f7f8ecf8e8f68cdf9ffe63afe3afe575f3afe549f334b4b668c7f9a9a8bdf20fe9ffe1e3afe8aef2c8a6f6a89df6a892f2c6620fe20fedd77d37a37a37a37a3377cb8b4f0e1dfed1dfe1dfe7a337a8fcf7a77a8f6f8eef7a8eaf7a8e7f2e7ad7ad0e738ccf373df318cf18cf33548f31dfe31dfe1e7a0e31dfe4b778e5f2e3574f0e31dfe74b4b373df2e34b4b38a5f7a33891f7a1e34a573f904f19feecba4a7a33afe812f572f903f4b31cfe815ffa0dfe7e6fdd1e33afe4b7a31e7a8f5f338e4f2e3571f0e3d8c6f830e9a3336fe2e37e5f830e9a33993ebeb81e3901f34b570fbaba7fef284bd4b4b8e3f8cbfc6feb6fe4b4b56ff4b547f4b4b334b4b8c5f28c2f1e4b2bac6fe1e4b8adf28a4f889cf8890f27cb6fe7fdf28c1f1e4b28c1fd2e7a4a4a7a3e056ef308c0f4b4b00334b4b04b4b08a3f4a0088ff1a006f6f008fef56df14b4b7a1d27b7b2fa28fbf3a8a8a14b7a4b56cf7b7b2fa28fafd0e4bd0e4b8e2f2e756bf774b4b72e7a0e727b2e76a277d4b1e76a2778f9f0a724b4b7a7a8e1f2e7a56af7a7a4b7a7a0e4b7a7a0e4b2ba2e7a7c6f4b0e7a6a0e7a8f8f7a7a2d0a0ad9e7ad2e7ad7a05ee1ca04ee1884a4a14a4e11e4aca0e15fbfb4a0ecb4a4aca4a4a1e1ca5caca5,0xfe0e611e6b9febbbb6d4c1adb7a2e1a804fe04fe1a1e7a1a12fe12fe7a1a1a91e1a0e62e1ad61a2e6924f921f62e1b91ff86691cf04fe1e6919f7cfe67cfe7cfe12fe3e69b7fe1b1b6061a43e00dfe091bf01e7a012fe12fe7a0091a0e0d1a03e1a00606d0e6923f400e63e060846fe46fe0e0918fbafe0bafebafe12fe2e60940e0dd1ad1ad13a3a0e1204fe04fe3a2e101fe01fe12e1a0e3a40e116fe3a14ddbd4418e491effa4491af04fe1e4917f144d01fe442fafa4ca0e411fe2e460e8d0e0dfe0e8d885b5b1001101fe01fe3e8ea0e8ca825e5b0e04fe404fe4104fe604fe04fed04fe61e46feeb46fe46fe04fe04fe6a46fe46fe04fe04fed46fe46fed46feea04feea04fe04fe11fe04fe404fe4d04fe45e5b06061e7ad7a7a0e6d61e1dce15b5b09ee13e5b916f1b9fe8915f7a12fe9b7fe661d1a8dea4ea0e4ea4ea44d1ad441a41a2e41e11e1a17e1a41a85e11e1a00ea00ea90ef90df008fff4a1e0550e024e089ff3a0e0774a4a74a62e7581f0e79a9a4a4a77aaaa4a9a64a0e94a6ca0e4a220f4a4aca66770074a3e0580f0e79a9a0077aaaa09a9a00e900ca4a00d4a1e0770074a1e50e08a8a008a8a3e057ff903f4b4b18fe90ff28d901f90bf357efbabad28baba05fabadba57cf334b57bfbaba8b6f8a7f893f64b57af4b733d34b27b7b2829a28a8a3579f4b4b37b7b2829a1e4b30e4b7a7a4b4b62e3,0x1ad1a03e1a906183f183fd0e63e06093ff400e6227fe27fe0e0933f183f00e5a002990e06a40dd1ad1ad8d7f2e3a40e3a93bf23a3a937f0b3a3a6f8f3a932f0b3a0eaa3a3a2990e3aea0e3a16fe0e3a4ddbd5e43a0e420b0b0e4931f0b40eaa442990e411fe4460e2d0efa20e60011aaaa2e23e5b02d1e2ea1e2ca2ca0e0a00a0ad0a60e0a61e0a927fe27fe0a0a21fe27fe27fe0a0ad27fe27fed27fe2e5b0a8d6f0e5b16fe1e0aca0a0ad1e0a4646d1a61ad6d1a44d63a13a13a8d5f5b5b3a13a13a10e0b1644661a1a1aa0e1aa1d3a43ad0e4113a43a40e3a1143a11b9fe20b0b5a6b7fe980b0b441412e41e1a11a5e10e1a41a41e11e1a004e12b801e802e81e080e01100e01fe006a80ebeb1e8eaea2e0064f00e064f0e60e064f588f00e6101fe01fe16a66ebeb0e6d460e166100104fe04fe000e04fe001fe001eb01a006a0604fe04fe00ea4400253f4404fe43e00e8000e60e161f880e6eb1e66a5e816bbbb0101161f587f804fe04fe64e7cfe7a7a6a6adce6a92dfae6a1b7a1b7a7cfe7a1b7a7cfe7cfe7a7a586f7a5e6a46460ebafe7a6446d1e6a67a7e6a92cfde6a447a47a1e4bafebafe7a4585f7a6a6a462e404fe422101fe101fe441eb0e2debebfa44d2101fe01fe1e11e4101fe01fe1e244114110e411d11584f141410e4192af929fbcfe40004fe04fe0e40e067e04c4c0e6925f922f62ebb6691df04,0xa0e1959f773a11e1a3a743f3a3aaa13a44e1d3a114ddbd447a6e4958f7744dbdb7a7a4931f0e4d0e4742f4413fe13fe4955f0b0b1741f00fe3770061a61438fe0b0b0954f0b0b1740f8a66d6dd6dddd5b5b14466336411d1931f4d5b5b8d8f2e5bdd38fe2b38fe2b5b5b0e74771710e763b6b6b7714fe6b6b77d6b6bd6b17177d746e75b3e75b5b201e23e02e20e0d100eaa0021fe200e93e0ca3a3aca0a60e0a0e60a0b0a0a00e61aaaa621fe66990e613a3a6caca66d3a6ca0a0a000e0a01e0a90a90a0a21fe0a20a0a5e0f4fe1e0aca1e0a0e2626620ecc2266291e221fe22bbbb3ad215b23a2cc58cf1e23aca3aca20a0a25e5a0e9d7e21fe220a1b21b8c9f1b60e5a1b58bf5a21fe21fe1b2949f04ee9227fe025e5ad1e21fe292e21fe2227fe021e00e5a058af5a21fe21fe02948fde9eb3e90a0a7a27fe21e15b110a0a15b3a1fafe611d03e121fe210e91e1caca11d3a1ca0efa0e21e5b3a3a60011aaaa2e25b0e23aca3aca20a0a25eaa1e9d2e9d2e93a0a3a23a8c8f3a6f8f0eaa3a589faa3e90a0a3a0a3ad1eaa3a0e92e3a946f945f00942f40a0a2e4067e04c4c1e62ebb941ff9fe60a0a0e6fafe61ebb6b9fe6d4c4c3e1adb20a0a1a7a1a936f7a1a0e5a1e1aeb1a1a0e61e1a9d61a3e62e1b940ffcfe93cf266939f0b1e6935f0b60e5a2e61b1b66ab7fe60603e1a4fa1a938f001a934f7a1a0e5a1e1aeb1a,0xd7760e3bd2e14fe975f7a77971f0b7a0b7a61e14fe1e714fe8dbf7dcfe1b70e14fe1e7a1e73b63b5cfe3b2e14fe1e7a3bab0e7ab3b06061e7a970f8e7a3745f0e03039e3b30e3b33d1e3b32efece3b30606d2e14fe0e3b974f7a6b7a96ff47a0063e14fe07a07a08daf0744f001e14fe02e7a96cf6b6b3b6003b0e14fe1e7a3bab7a00ab3bd77d1e7ad2e7ad7a4e1743f07ee123fe03ee1774412e40e12e414fe643b3b34423fe444e12b40b0bdd7a0b0bd6bd7a47ad6b0e10e4dbdb7a7a440b0b148d9f1742f41e7a10bd1d41e0b123fe441e7a1e0b1aa0e1aa10b0b44114412e4141411e466332e45e15b46e12baaaa0b0b000b0b11e0b1002e10b0b7701114fe603b3b300104e12b0b0e60b0b6610b0b774e610e63e15b62e12baaaa773bd0e7741f6e737673761e13e72b2b07762e3b14fe73b773b6b2e1d71772e5740f0e70e2bdc0e3b1552b96af969f966f4007700749f00140f067e04c4c0e6965f961f62ebb6770e651e6748fbb690fe6d4c1adb7a1a1a0e395ef771a33936f1a1a7a7a0e1a747f1a1a0e30e61e1a3d67a0e6964f960f61b1e61b1b95df95cf66953f0b5e6935f0b66919f7a66dcfe1b65cfe5cfe6061a43e095bf0952f0e0934f1a07a7a1a00745f00330d1a03e1a006d0e6963f400e6000e60060095af6b6b3e60933f400918f400744f0011bf11bf0dd1ad1ad13a3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 799 [0x541077823544bd077823542bd07892f23541074ed78235407782354a7d072173f35410748782285407782285408077822854081008e878228410778228184107a8782284107782285841074b7828541077828f954107a4e228541072cb54106228cb54107782cb54107782283540800878228318410083878228541738782285410084b7835410723cb541077831d354107597823540800859782318410085978235840759387825410087823541dc008782354140d008782354086a008782318416a008782893584073878289541008da7823541008d5d78354107782354b2d07782ddd541077827dd5410748784923540087849235408008784923184100878492358410087849228541008a9279354172793540817e8279341072793184162793184107a827934107279358410738279541072792854107fb2793541008f2d27954107e3d27954107782793540877827935408008e878279341008782793184177827931841008a87827934100878279358410083878279541008782792854100848782793540087883d279354008f2d7827954100878e3d279541008782354e0d077823540841d77823184141d7a8782341041d08073f78254107782f6e54107e8a4d234107a4d23184107a8a4d234107a4d2358410738a4d254107a4d22854107ead2351064809235107a90923510709235103c70923508107e80923106,0x38fa25410748387823540083878235408008387823184100838782358410087823935107fa23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2428 2238 [0xbfd2fefa0dfe9ad666b3923f46b895af6b289add8b18b2959f8b8a412989fdd8b1148b2958f8b2985f8adbcfe4767761986f08b8bddbcfe13a3a957fd5fe04fe44ddd4d3a142956fd6fe0ad8b630e68b8b5560e58b8a8a61e563353e6fafe160e166568b68b0e68b8b60ebb8b4e691df916fbbbb60e8b1e60e8b62e1b15fe8b0e6953f768a8a0a3e6939f0a6691cf915f0e1b60661a4fa00952f2a938f91bfd3d1e6b1a6b13a3a0e188a8a3a2e18a8a12e1a0e3a43e1ea16fe3a1ea1e8b4416e429a9a0e4951f740eaa449a994ca0e411fe440e4a221a1a24c4c23b3b20eab22922ebeb1e1a20e62fbcbfbcb2662e21b1b15fe2662982f3b20eab3e29226a6a20e1b2fafa00fa0e03b3b00eab0091a0ebeb1a1e01e2fbcbfbcb2202e20020e0981f3b00eab2e209206a6a21e0221a23a3a23a73a113a0eaa2e23a3a220e3acaea3aeaca3acaea224222e40e2442980f120eaa3e2ca22eaea1e4226023b0e2d3b3b1a00d21e1d6e1de5de2bac2e2b70e097df97bf00977f400749f0017fe0e060e014fe603b3b30e4112e02b2b00e38fe02b740e70e677660e766714fe673b3b377d470e1775775b5b3e72b77000e703b030014fe06770014400d44773e07002b0068b8b001e4c0e63b1e614fe66976f973f6410e6748f6bb65655b60668b62b8b2b1c1cd774c0e7a1a972f8e7a3747f1a30e1a39e3b30e3b3332fe3b3bdde3b3,0x8a8a42e13e3994ca441e10e4a1e6b36b3a43a3a32e3a88a8a3a0e533a5e33ae5fe3a3aeaea2e3ae3fe8b8b7b0e5e2fe58b557b7bddffe8b778777b287b6b0e7aba28badd8b117b217b2d7b6600996f994f8b597f6654fe3e61e00e62254fe54fe0e20020018df1e2bbbb0e2018df596f6b2e20e6b20e6b22eb0e290e26b6b595f26b6b215fe0e6b2fbcbfbcb1e15fed6e54fe8b8828288b8b1e26628b215fe8b8b21e54fe0e2995f22993f21b8caf1b615fe15fe8b1b594f15fe54fe54fe1b2281b228b1b228b8b20e15fe0e2d2215fe998f1e2997f221b1b0e8b315fe333e26a0e29221b8b1b215fe593f1b31b362efa39a9afa0ed2fefafaeb0efa9fafa00d2fe592ffa9a09ad0efa0e29acb9acb6b26b54fe54fe6b6bfa2e6b006b0036b333e26a0e292206b6b591f03038b0e2d0efa0e20e8b20e8b3e28b8b590f213a2e2ca1e2ea2ea8b0e2d0efa0e2448b4410e8b2e2410e2ca2248b8b58ff22414166811ccfe62280d0e2d0efa0e21204fe20ed5fe2e23a3ad5fe58ef213a291ef1e2ca22d0e2d0efa0e2d442d6fe0a0a2e244d6fe58df20a4293bf22ea1e21e698bf988f60ebb3e68bbbbb64c6990f98ef8b5925ff9fe0e8b8a4c8b31adb8b895ef8b288a2e6cffe0e698af987f62e1b6695df15fe615fe15fe8b3e693cf26691ff8668b8b1b1b6cffe698ff98df8b3924ffcfe8b8b895cf15fe288a6031a400dfe95,0xb49a99a93e6b46b6b0e46b6b3e46b0e46b9a9a0e496ff6b40e5a449a99490e49b6f440e4a4ddbd4410e420e496ef10e499ca5e44a4a4ddbd5e41a4413fe13fe41a1a4420e496df0b0e499ca0e4caca0e4ca4ddbd443a0e4ea9a9a0e4d140e11fe449a99411fe444a4ad404fe4dd5e11feddb04fedbd46feddb44d46fe1e11feead04fe04feea2e40e11fe1edb4404fe499cf1e40e11fe4598f11fe1edb2e4ddbd44ea8a8a443e13fe1edb49a9f1e41e13fe1edbbe4ddbd4416e4985f04fe04fe0e495ff11fe411fe11fe13fe2edb4ca1e48efe9adfbb169abf8dfe9acf1b80b0b8a9889969aaf97e42e1aaaa1419a994e41141e1ea4d1ad13a20a0a3a10a0a3a9a9f0ad13fe0aea0aea4d3d441441241e544599ca4410e4a554a54ddbd44ea04fe04fe443e13fe1edb4d04fe04fe1e41e13fe1edb2e4ea44ca9e4364a4a3a4a03a50e3a771e51e3aeaea1e3a85fe1864c85fe20b0b5a96a6d7ad85feecfe10ef10ef485fe85fe0085fe2e09906a6a7a0e09a4f07a01a062e0d10ad10a6b1a14636d4180b80b0b80baaca806361410210fe210fe10fe21cc2ea4c610fe12d6810fe728f7a5a98d6e9fe4669a0f67a0e61e46600634e66a6a666a6a664a6d13a10a0aeaea0aea0a66d40b0a0a801310a20aea30e614661e5665caca2e655658b8b008b8b008b8b010e01e108b8a8a01e105e3094bf100e11e01e8b4414114a2e12,0x1e0a1ad13a110e0a3a4e116fe16fe12e1a3a1e10e0a10a1d1116fe16fe12e1a3e3a19d1f49d0f140f0a0a8efe0a0a9cff90fe0a0ad8dfe20a7a0a28829cef5cfe0a20a24ecfee9fe7a5a2882609cdf11bf029cbf0dd1ad1ad3a9aef9a5f3a0e52e3ad50e3a28a8a3a53a25a5a3aaa3a3a01fe01fe0e3a553a01fe01fe51e3a1e0a1ad1e0a3a0a3a0a1e11e1a14e3aca5b5b3a5eaea3a2b2b3a0eac3a3afbcbcb3aca3a3aea3e3aea00ea0e8b0e68b4e48a8a6caca1e64a664a4a61e8b008b41e08a8a1e0caca2e0884880e42e8caca58ac82b1e8ca88eaea88caca00ca8b8b14008a8a0e00eea0e064e00e8b0e68b8b12e3a8a8a3a0eea6e3a221a0e20ca3a5b5e13acb3afb1e1eaca3a3a110ea0ea0e8b2e48b8b1e49bcf1e48b8e41e8bd6b8b8efe8be2fed1d18b59af9c3f9c1f98ef0e8b11e8b961f8bf9fe9bff9bbf9b4f9b2f7b81fe49c5f6bdb6b81fed428a28a8a2973f8a29baf0e6bdb8def4edb6b9a9adb7db972f6bdb0e6bdbdb90edb9b9f2edb0e6bdb9a99a93e6bd1e6b8dfe6bdffe8ddf782fe76b599f9c2f9c0f997f6b98df2e6b77971f6b960f5e6b9a99fcfe9bef9b8f9b3f9b1f97b82fe4d7a6e4fa9a9a0e4970f7a40e5a4490e49b7f2e4ddb4dbd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := dS 794 [0x541070ae2354160a4923584170a4923184170a49228541748fb23540748fb23541008fb23540807e8fb234107fb23184107a8fb234107fb2358410738fb254107fb22854107fb228354100859fb23541008fb2dd254107fb2dd23541008fb25f2f54107fb49231841008fb49235841008fb49228541008fb0a235410082dd49254107fb2dd492541008482354c0d07235408c0d072354081c0d008e82341c0d07231841c0d07373f2341c0d07235be41c0d07a82341c0d07235841c0d07382541c0d07228541c0d0749231841c0d00849235be41c0d00849235841c0d00849228541c0d008fb23541c0d00848782355a07487823ac407487823a1d40778e3e23540748e3e235407782355a107782e6d541077829dd5410778d3e354107fdd78254107782f5d541070b7823408077823b94080772d782354080087823540828d0086978354080769782354080087835408e907487823540874878235408008697835410748e8782340748e8782341008e8782340807782343d410748782318407487823184100878231840807687823410748a87823407a878234080778239841074878235840778235840807c878234107483878254074838782541008387825408073878254081008e838782410738782184107a838782410738782584107387823b541008387825412a0083878239510738d9e254107fa25410678fa254107,0x49228f954100849228318417eb492354100849235417a008493f9541072673f35410723573f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2516 2031 [0xbaba5e6ba66b6bd6b61e6b9a7f9a2f8e3f8cbfadfeabfe6b5a0f29a9a27cabfe978f6b967f2e6b94cf2943f892ef8927f2baadfe1e6b30e6b9a29a26b6b9f0f0e6b59ff77966f6b7b7bfe449e7f6b0abcfe9e0f9d7f0a6b9bfed6b6bd1e79bfe9eff9edf6b7bfe977f6b29dff16b6b1a78b9bfe8b8bd6bd1d18b59ef990f1e8b11e8b965f8b7b7dfe8b8efe9e6f8b0a925f9def9d6f0ad9ecf6b1a6b7dfe13a28a28a8a2976f8a29ddf6b6b7a2e1a6b9a9a1a0e7a6b1a0e6b1e1a6b1e1aeb1a1a9dcf0e1a0e6b1a9a99a9d8bd1e6bd6b6b8b8e2f77efe78b59df998f298ff1e8b277975f8b964f5e6b27b7efe8b8dfe9e5f8b0a6a924f29dbf9d5f0a2dd7a2e1afa9a9a1a1e7a1a5a5a6b1e1a41e1aeb1a1a9daf0e1add0e1a6b0e1a9a99a93e6b7a6b8e1f7a8ffe7a6b59cf2e6b27a7a974f6b963f5e6bbaba8ffe449e9f9e8f9e4f0e6b9e1f6a923f29d9f9d4f9d3f2d13a10a0aeaea0aea0a1a6bd110a9e2fea0add1ad1ad13a3a1d1e128a8a3a1125a5a3a0e101fe01fe11e3a9aef11d4e1ea9d2f3a1ea1e0a1ad13a110e0a3a2e116fe16fe13a19a993a10a0a0e116fe3a1dd0a0add2e0a10a1d1a0a1ad27fed1a27fe1ad27fe10a1a13a13a13a8e0f174cf3a116fe16fe1159bf13a13a1ca0e0aca3a110a3ad0e16fe0a1e1a1e3a1dd1ad1ad8dff2e3a40e3a989f0a0a3a11962f13a16fe16fe0a2e1a3a74cf3a3a0e1,0xa400253f41e05afe69f4f9caf6366180f5acf69a9a669a9a3e618fe69fef9fdf2e69a9a6b66b69f7f6b662e6ba0bf1e6a07f666b5abf0e6baba66baba5e6ba6d0a64c4c61a03f4c4c0e69f3f9c9f5e6bbbb64cdd6d3dbb4c170f5aaf564cdd86bf06bb6bbbb4c64c0e69f2f9c8fae60e0662e0664e04c65afe6b9bfe4a03f01e8ad90fe64c7d630e619c7f261e52e694ef13e62e5650e6b5a9f6b6b96af6b946f92af7b79fe1e6b4c4cd6b1e75afe6b4c79fe97df6b286b5afe7a6b736b8b4c8b8b4c34c4c8b5a8f4c9a9a4c4c9a9a3e4c7b4c1e69a9a2e6b660e6bdb1e63666b5a7f0e6bbaba0e697cf3b60eba3e69960eeb66ba63e6b9f0f6b9d1f0e6be3fe6b5a6fcffe1e6b969f0e6b945f929f7b6ffe66d6b6b97fe1e769fff6b9eff6ffe88a97bf8a28d5cfe648fe78b68b1e60e8b63668b5a5f67b7b667b7b5e67b6d69eef9c6f68cdf6615af5a4f99bf99af60e9a1e697af15af60e2afe6694df2c6692ff6a662afe648fe6e69edf4006b6b3e097fe5afe5afe09a9a64e06b0069ecf9c5f6366171f5a3f69a9a669a9a3e61cfe69fef9fdf6e69a9a97fe6dd648fe48fe0e6d6b6bd48fe9ebf9eaf1a1a9c4f338e4f3b0fe348fe5a2f999f8991f0e9a983f833979f3b968f1e48fe3b8dd899944febeb8928f936feb0fe3e6b001e6b00e6b1e06b0d6b00e6b442e06b66b69f7f6b1e62e6b41e63666b5a1f0e6baba66,0xeadd1ea1e8bd6b1e18b5b0fdd29a440e1aaaa19a999aca4accfea6feddd4a144a115dcafcfccaca6fcca2ca163124c4c0e6111aff5affdccfe264a60e1aaaa2e6164a3e1caea84c4c0e61d1e1804fe04fe62e12e6ca161e18a17f0e87b287b0e2802d228a22d4a771322108a8a00efa1e20e12264a4a1e11e2113e2ca114a1201e200e21e02058e051e271efa0e27b7b67b557b5aef4a4a7fabafaba3ba4a3eba333eba1a91a95e31eba2e3baba33eba333eba43fed3ebad2eba89896baba0e3ba5adfbaba04c00efa4e7a4a1a0095e0d3fb03003eba003ebacb0ba0baba4a4a002baba6e09a00efa4e7a4a1a0095e3d38bcf03033eba005eba30ba0baba4a4a000e2baba5e03eba113eba7a7a2eba7a7aba5e14a6e149a441ffe7b40e7b0e43e7b949449a49a441ae429a2d9aa10f60e360e36338bfafadfa9a8b11336114a1a02fa01f9f6f4d9b0e06b6b3e0e6fe06b0a0ef6b4e03e6b006b6b3e06b0d6b00e6b442e05afe97fe9f5f4006b6b3e04c0e06b2e0ae76e0ae77e0e6fe0e7aa00f009f8f07a141e0d10e0fa8a8a01e108a8a1002fafa0950f100e11e044c4c0e614e42770e697ff760eaa3e6ca4a661464a4a68b61a0e63a412e3a88a8a3a1e13a8a8a12e1a3ad3a3aeaea2e3a8b0e68b8b668a8a1e52e6561e8b2e00e188a8a02e18a8a12e1a1e41e1eaf4fe01ea1e8b0015e4029a9a0e097ef700eaa009a990c,0xd112bfe11442bfe5b5f110a1cad228a7a27a20e8a3e2a28f228a8a7a7a220e7a1e27a8a1e26a3e26a6a228a8acaec8a560ea22d39a8adfcfc5fcca0efa215b5b1221212210e5b1a1af0e1995b0e1ca110efa0e21214e24e12e20e15ca1e21e1ca5ca50efa2e24e14e23e1ca5ca52e31e9a3de100ee57700d5e31e11e500e9a1e31e0cb30d228a77228a0e28a2273e22e8a49a111e28a8a4218a9a9a112e8a2e8b5b4f0e28003e20e7266fa8628536378b68b0e68b8b65668b5b3f68a8a0e61c2e61c1e8b1e328a8a4c3e3994cebeb1a4c91e30e61e3cb80e631e60e8b338b5b2f15fe868a8a66333b332e69966a6a8663602fe3fa67aa20f1e3fa6063e3996ebeb1a661e3dd1e63fbcbfbcb2e6b630e6b20e6336b5b1f8600333b332e69966a6a86930031e8b7a6b1e11e8b3e19a999a0e18b8b3e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 := dS 758 [0x285410748235432d0723540832d07235408132d008e8234132d0723184132d07282f234132d0723cae4132d07a8234132d0723584132d0738254132d07382354132d00822854132d074ce254132d07270e54132d074ce0a2541070a270e54107486c2351076c23508107e86c231066c2318106a86c231066c2358106386c251066c22851066c22835107596c2351076c2893510799d6c2351076c235186e07e80a6c231070a6c2318107a80a6c231070a6c2358107380a6c251070a6c22851070a99d6c23510086c24d2351076c235132d072ce6c23510716d2398416083f23410616db0d354107733f23541072782f354107b8e234e0d06fbe2354e0d072e73f354e0d07a8234e0d06a8234e0d107b8e234e0d107592354e0d07592354e0d1008289354e0d07fbe2354e0d1008235d2eb2d06cbe234b2d06d73f2354b2d072c73f354b2d07235d2e106235d2e1b2d07cbe2341b2d07a8234b2d06a82341b2d07592354b2d07289354b2d07fcd23a73f4107003f2343dd107fcda8234107a82343dd107a823f1e10623ebe410623773f5410731d3541092d759235f1e10723541cd2f0797d3541092d723541953f0728935f1e107772f2354107494c354107493541e9074849231841768492341074923984164923984107492285408174922818416a8492284107eb49228541008492285417a0084b4928541074928f954107,0x24d235841073824d2541073824d2354100824d2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2603 2311 [0x1e1a0330330e032a2a335bbf303030303e4fee4fe4a4a0e1ea3a00ca1e13a4a3a4a14a2e0eaca3a0e10ea0ea0055443a553e744ea2e3a401e3a0e50a0a000a0a03e0a10e00a0a9a9a02e159a9a03b3b30011e051e0a1e03e0acbdbdb00fbdbdb000adbea3edb00a0a0edb5e05500aa5e0a0e0caca1e0a0e051e11e01e110fe10fecb1a1a00fb1a1a00141100ca0100111a17e00a0a440a0a1002e0a2e159a339a00aaaa0e05050a0a440a2e4002e0a00ea2e0acb0afbcaea0a0a0e0ca00ca0efa1e21e5b21e0225b220e5b225b2fa0e20e5b2627b2e2a3afa39f2e2e3fe75bf8a5b9f2260e28a2e20e8a1e2332e21b1b0e215fe22d9ad1e9aa34f9aa29fc7fe1e2a5b8f9ac7fe68bdfa14f61e2a2c6a6a2c9a9a39aa36f1e9ad6d61e3d29a27a1e3882820e32e2ae3d3e3a24fbe3eb2e3eb2e329a9a23e39a2237a1e2a33f221e320e30e23a23f3a12f1e35e20e38afafa229a9a3e2e2fefdfe0e248a5b7f0e24a4a0e21ffe228a0e23e8ad3e9a2e8aa32f2a31f20e8a2e2dffe7758f71e8a5b6f8a2e9a22a2ff7a2dfa2af2a17f2a10f22e8a229290e26a291fe220e8a9a1efa0e9adada1efaa20f4a4afa2a5a5a1efa99afadfafa0e9a1efa92da2bf4a221f8a14aa6fe4aea9afafadfa9aa2efd4a4a1fcca70e2d0efa1e2d21a1ff117e2120e1ca1ca2dfe0e2d0efa1e242bfed11d210e210e2a1ef22bfe0e20a2ca1caca1,0x1e0a1e1ca5caca50a0a7a9dfe1e0a11e0aca4e15ac0a0a1e1fbcbcb0e0a6e1ca5ca51e9a5e32e9a1e7a605ee3a3df9a34e9abe30a0a7a2cfe0a0a13e0a1e12e0a2e159a60a0e30a0e60e150a0e60a0a6610a0a8a8a62e12e6164e151e9a5e32e9a1e7a605ee3d9a34e9a02ee35e9a7e39a9a0e7a61a91a97e3a3cf9a34e9a2e3cb5e9a7e39a9a0e7a61a91a97e3d9a34e9a30a0a7a2cfe0a0a13e0a1e12e0a2e159a60a0e30a0e60e157a2cfe92661ca119a30a0e60a0a6610a0a8a8a67e12e6164e157a2cfe92661ca0e13ea9a3de8a7a7a2e2a1e52e8aae105ee51e9a2e31e7a32e9a2e4a05ee34e9abe3000a0a000a0a03e0a10e00a0a9a9a0e0550331059a9a00e3001050e0a3bf0050a10a0a4a4a0a0a1002e0a2e159a339a00110e050502ee8a3b3b1e2a3b1e52e8aae105ee502ee8a7a02e2a7a7a03e2a8a8a5e17e55e9a4e33b02e39a6e4a7e33e9a03e31e9a2e31e7a32e9a2e4a05ee34e9abe35e9a4e33b02e39a6e4a7e33e9a03000a0a000a0a03e0a10e00a0a9a9a07e159a9a00e30011e0d0050a10a0a4a4a0a0a1002e0a2e159a339a00110e05055e9a1e00e9a0e03b3c3c09a9a091a1a2e02e9a1e60069a9a1a0095e09e9a1e04e9a0e03babab091a1a2e09a9a01e9a01e60069a9a1a0095e01e9afb0fb00cb0cb1e9a5e3b2e9a2e41e3b1a31a31a31a31a331a330e1a34e9a2e3b1e1a2e310ee2a2e41e2a,0x2b0000fe00fe02b0e20222a1efa23b21e2a5e2bbbb25255b20222bb5fe2b1c1c7e2a1a21a20e2a31a31a30e1a39e3b7e2ade3b33e2a8ad1e2a22e8a88282e21e8a1b71b70e2a228821e8aa46f3ba40f3b2e2a228823e8a02a2afa7afa2a2aa49ffa1a00fa02a2a32e03039e3b30e3b33d1e3b32aae3b37e2a3b4e2a880027e2a1e01e2a08020e2a3ba45f003b0e2a22883b2a2a00ab3b6e8a7a7a1e2a207ee14e8a03ee16e2afad1e2a20e10e43efa0b0b10e412fafa10bd1d41e0b1a44f4412fafa1e0b1aa0e1aa1224210e20e1212e2144004e25e15b26e12baaaa2200e211e24e10e20112a203b3b300104e12b0efa0e21012e212e2008e12baaaa3bd3bd1d00fe00fe5500e528a8a2552332d1d2e10e55b5b0d50e02a020e3bd3b03002a0200141e12e02b01e52b8e7272e25e2a3e2322d21e8a1e28a0e22e7276e22e8a0efa001e31e01e1a0e033021a01e1a02a2a03e2a0e00e2a1e05e201e2a08a8a1a26e73a71e23a3e8a6e18a8a40e28a8a1e20e8a1e46e22e8a218a07700fe8a08a01e7003e7030e03070703e70e03002b3e700773b03002a02007710100d02ae70e0221a0e208e13a002e2004e12b1e31e9a7a0e3be7a01ee3a3dfa3cfae3edfe3e3ebeb3e31e9a5e32e9a2e7a05ee3cb2e3fb04ee30a0a7ae8fe0a0a11e0a1222e5b0e1a3bf02e1ca1e15b10a0a7a2cfe0a0a13e0a1e11e0aca7e15fbfb0a0ecb,0xe7c607c7c460662e06060e0602e606091e01e7cd7c1e71e7c3a74e7c770e7c4477c0aea0aea4caeaea777c600ea1e74477e48a8a14418a8a14949a0e4118a8a1201e200e23e020ca9e01e2720e70e27e74b27bfa2fa278fe4b823e4b1a1a3e4beb71a779795e71e4b2e78fe4b4b78fe0e4b2e85e4b43fe73e4bd2e4b6a78779797e74b4b3e7003e7eb01a009097e70e4b007700e2003e7cb04b0074a6a4a4a00a4cf026e04b4b0efa004b04b3ba50f4aeb01a00900efa5e0d78fe7f3f078fe5e4b003e4b816f04b00e4b6a4a4a0090e4a04b4b5e03e73a3a3e7973e4bd4b5e74a4ad70a77ea7ea74b7d99a9bea770a0a00ea79b703e7443e7949449a49a4474d1e4ca7e43e74a4a3e7eb4a1a4a4a6a4a84a4a7e7ca4a4a3e7003e790900d020074aea4a4a5e088001001e12e00e101fe01fe12e1a0e021e1ea2201e22e022e0a3ef700eaa6e20e0201e200e21e0200e2a203b3b1e2112e02b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 := dS 773 [0x41072b0d3584107382b0d54107ba2b0d5410722fd3541078ad2351062354140d7a0082321e4140d072354140d7ed008482354140d723541b7e072354140d3c7683f235410723184140d073ad2341066823416a0723584140d07c823416a0722854140d0722818416a0722858416a07eb25416a07a9c5d23541008c5d2354081008c5d23184107c5d23584107c5d228541072ad23510687d235408100887d2318410787d2358410787d22854107f62f2354107289355a10723583f54107383f23541076828934107c82893410738289184107382895841072895412a0728c895410728954140d0728918416a0728958416a0709d254106c5d28954107a9da235417da23540817da2318416da23184107da23584107da25416a07269d35106da269d3510738da254107d5d2354081008d5d23184107d5d2358410723643f54107a923e2d54100823e2d5408100823e2d18410723e2d58410723323f5410723d9d5106382e2d541070a2355a1070a61d354107690a354107680a2341070a23984107a8380a24107380a23b541008380a25412a008380a2395107380a5b54107380a8c541070a23b35410080a239351070a5b354107a80a22841074b0a28541070a28f954107380a22854174b0a354107283f23541070b2f2354107e03f235410723183f541074824d23540724d23540807e824d23410724d23184107a824d234107,0x2b0d3540810082b0d318]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2644 2641 [0x2e200e10e02200e2102e12e011002230e25562556e23e5251e2a2e9ac7fe2a5bef9ac7fe682efa52f6a4bf2aa3ff2e2a2c6a6a2c3e9ad6d69a29a0e29a0e2a57f221e9a222a5bdf22322a54f2a51f2a4af3b20e3c6e290e9a2e1a9a1aa53f1aa50f1a7a2a1a0e5a1a1a0e9a6e1ad9a1a0e9a1e1a910a0a3a70e0aea1a9a70a0a3a10aa56f0aea0a8a8a1a26e73a71e23a0e101fe01fe13a10e8a11d1e1a55f11aa3a2e1ea0a0a1a213a3a1e13a3a71e3a0a110a2e3a0e1ea221a222e3a23a3aa4ef3a3aea3a3a2e0a3ad12e22e3aea110aea0a707ca8a8a1a1e23aae73a71e23aaaea0e3aaa3a3a1e5353aa8a8a7731e23a4e73a3a73a3aea3e3a0efa2e40efa444a4afaa49f2afa0e5a2efa92e9a1efa9224410e410e4a48f10e4991e40a2e40a0a224222e424428c0e2422442a47f8c2e2caca22caca0e2ca6e44a4a3a18a3a0e8a3a3a9a993aca3a0eea2e3a8a8a4e3aeaca3acaea224220e45442558e25525884a4a14a0113a5e1ca00ca1e1fbcbcbfb1e10e0ea00ea2201e20e05caca2e02bacac0fbcbcb0caeaea1e0ca8800e82e0eaea52e0ac02b0cb0fb0eaeaca0e0ea22422caca2e42bacac3e24e4ca1e40ca0ca001e20020e026e08e20e708a8a000e8a08a8a5e739a9a31a1a3b334c91a1a939a9a31e69acb9acb0e72e63e788a8a0e83b331e63988938a8a306a53f4062e06060e060606060e06d0e6fbcbfbcb,0x218f62e0a665bfe1e6ca2e0a1e6225bfe5bfe0e28220e675efcc5cbf282000e2ca3e21e5ad3e5bfe0e5a0a2992a6bf91e0a1e2668e6f75df65a5a0a0a5caf5a0e5bfe20e9217f90a0a20a2a66f0e5a0a21e90e294fe0e90a0a20a220a0a20e0a0e2d220a94fe0a1e90e0a820a0a20a0b0a80e0a20a2a68f0a0a8a8a33e20a8a2e0a320a36225bfe5bfe229222e98229a0f75cf5a5c9f980e6002a67f5a2abab33e299a220e9300388d88681e9d1e898d8aa5c8f1e8d881e18aa1991120a0a25a0e2d2e5ad214eaa113eaa15ee51e2b0a20a0ad0a5a5a20aaaaa0e0a80e0a8d1e0a20a2e20a10a0aaaaa0a0aac0a0a520a50a20a0ad0a9920a0b0e0a20a110a0aaaaa0a3e20a20a2ca0e20a0e20acaca993fe415c6f61c2542299d93fe93fe37a997a60e35c5f3393fe93fe933228a8a36302fe2e30e93fe32e930e9d93fe0e7a90097a3e45c4f33e43436a44003e3fb34fb1e9000e922325560020e55e211e2ca2ca7e58a0b0b49fe9d118aca1949fe1c67061ca5ef65c3f99d0e49fe1b8a1b21b31b60e5a1b1ba5df5a1b1e49fea5bf2e9661b1b5c2f5a1b49fe1b1e9d49fe9909a021e00e5a00a5cf5a01e49fea5af949fe49fe1e91e05c1f5a01e90efa25b5b65525acac4e25ca5ca1e5bca5ca5070d1e5ad2e5ad5aae1aeaade57eaa9d9d3a8a3a21e1aaaa13a1e11e93a0e15c0f110eca6e100e200e21001e12e0110031,0xa7bf7a7aabab0e7a0e6a87a7a1e6a988d6a06a6a40e06a6a46a6a1e06a080e089a9a2e0a7af3b00eab002e6a06a6a81e0ebd44ea0e4111a1a4e411412e4a79f11aaaa1e1411e40e1caeaea070d1e3bd2e3bd3b1e1d6e13e55b5b7e5de2bac2e2b36a5062050533d6a6a3773762f330e88a8a36992e30e6a39880e3d6a06a6a46a6a000e303003030e02e309030309007744ea5e41414caca2e141410e4caeaea2200e22e52e00e5acac505fbcbcbfbcaeaeaca0e5ea0efa0e2101e11e22e12e200110e050540e2422caca2e45acac3e24e4ca1e4050500440a0a440a2e4002e0a00ea2e0acb0afb0aea0a0a0e0500526a76f2c0e62ca6efa6df60e9a0e63e2c68e8f62c5d2f2c21df6a63fa60f697e62e2a75f1e2881e40fe0e29a2f760f40fe5d1f221cf2a62fa5ff0e295e20a22d220a94fe0a0a8a8a0a0a881e0a1e20a0a0b0a7a5bf1e20a2e20a227a2e27a1e5a2e2e9fe75ff5a5d0f27aa5af0e2003e2001e0a000a0a1e00a0a4e1ebeb3e00a0a000a0a1e11a1a01001e11e01000e10e0eaea1e0cccc13efa2a6cf20ecca69f20ecc0e10e21100cc5cef11220e96a6a666a6a5aa6bf80e9a74f6a90e7a96a6aa6ff6a5a5cdf7a9226099d62e989a73f0905a5a0e64e0906062eaa0011e9d0e900d1e9101010e01aaaa115ccf10101d4ad4aa69fd4eaa11e91001ebd00a6af41e11a1a001e100114e0110eaea1e60a0b0a,0xe0110e0aa13e4100e1998bfe0100d1100d0e2d0efa1e8280e25b5b50055acac5e25ca1e22e5b0e20e5bca5070d1e5ad2e5ad5a1aeaa3e55b5b3e51eaa9e2b9eaafcbcbc1efa29bcfcfc2fcca0e2bc25ebc2e7a22a84f1e6a3e20ebc0e822ebc227aa85f2bc5dcf0e820e1cc1fa21ad112140e25dbf2201e200e20080e24e00eea0e0113e0eaea0e01e200ecec2ecc0e2ec1e2fb2ecec1e21ecc2ecec2ec1e2502cc5dafec20ec001ebc0006dfbc000efc00fc4a00fc4a4afc4e00e0a19fe1e80e0a880a0b80e0a001c001e0a5fbfb0a0ecb1e0aeaea0a0aca50050e2bc25ebc0e2321ebc22a84f1e6a3e20ebc0e822ebc2231b2bc5d9f82810df10df84e113f7a1e6aa82f6e6a810df10df7a9a3f7a764f7a113f113f7a7a5d8f7a5e6acb2e6afbbe6a9a6ad886abdfe1e130f6aa81f1e6a66a130f130fa7ff6a6aa78f130f5d7f6a1f5f88bdfe6abdfe88660e2bc25ebc2a83f1e2921ebc22fa6a6a3e20ebc0e822ebc22302bc5d6f82bcbc0e8d88bc8221ebc3e8a75f8bcbca7ef88a77fbc5d5f81f4f8891e898890e81e4cc9a4ecc0e291e29a0efa22e189fecc10e2114141cc72fe111e85e5a99d1e89a88d3e89697a0e87a7aa7df8875a5d3f7a91e83e5a881e9881e45a5a0e84e494d460e965e4112e911991178a66a1a411001101a6a14bb1066016a7cf1c67a6ad1e6aa7df6aa6ff7a7a6a7a7a1b3e7a88a7a87a996,0x92ffe1cc8a2bb0101cca88fccbb10cc99d0e2ffea91f9a8cf5a5a92ffe2ffe1b8a0a1b1ba89f21b1b6a1b30e5a1b1ba87f5a1b1e2ffe991b1e90a1b8e9f1b5a5a0e1b2ffe0e1b1e9d2ffe99a90f905a5a92ffe2ffe0e8fe021e00e5a00a86f5a01e2ffe9901e9e8fe0e05a5a0e02ffe0e02e9d9d3a8a3a21e1aaaa13a1e11e913a13aaa1e10e91d1d1e199e5fe3a2e1d1e19d00880]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 := dS 770 [0x4b2285841074b25417a07228bbd5410722854104d07228f954081008228f9184107228f95841072288bf954100871d22854107228bcd5410722873d510622873df95107eb2f9541074b2f954107228355a107682283410738228584164838228541738228540817382281841623b28541072285412a072392851065b2285410728c285410748eb235407eb23540807eb23184107eb23584107eb382541074823547a072354087a0723540817a0082318417a0723ece417a072358417a073825417a074b23540810084b231841074b2358410723bbd541072354104d0723f95408100823f918410723f958410771d235410723bcd541072373d5106382f95410768ba234107c8ba234107ba228184107ba228584107ba25417a07ba2f954107a92326d54172326d5408172326d1841072326d58410722826d5410731d235408100831d2318410731d2358410731d22854107bf2f2354107a9293d3541008293d354081008293d3184107293d3584107293d2854107259d35106592355a107596823410723d6d410659c823410759382184107593825841075923b54107592395106595b25410759ba218410759ba258410759226d541075931d2541074823541dc723541dc3c7231841dc0723a83f41dc07235841dc07382541dc07ba2541dc0797d235408100897d2318410797d23584107783f2354107a92b0d3541008]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2708 2976 [0xb0e2a94f2a92f2eb229a9a1e20a99d220a0a0b0e0a2aa0f0a0e290a0a2e20e98978a8a99a299d29979a91f2292299ecfe769f5a5e3f9962a9ff5a2e2a9df1e297a1e5a2e7a9a90f2290e0a0e60a0aea0e0a990a0b10e0aea0e0aea0e0aa8ff20a0a21e5ad2e5ad5a1eaa01fe101fe10e5a220a0a19a5f1768f10e5a11d115e2f1a98f2eaaea8eaa8a2eaaa8efaaaa0a0aebd0a11767f110a0a62e0a5e2f0a0a9910e0a12e0aa8df10e0ae5fe0a0a91e65a5a5e1f260e5a0e6a9bf68961e9a8cfa74f69d69900260e5a69906890eeb60e0a73f6940e24220e410e21e4a97f24e4a72f3e4ebd0012e05e0f102100e19911a96f4e0a8bf1e08bfe10201e200e20080e24e00eca4e0ca00ca0a0a1e00e0a2cfe0e0caca1e0a00e0a2cfe2cfe1e00e80b80b0b80e0b87e9a9af1e81e98a4e89890e80b0b85a0b890e80b80b0b80e0b83e9d1e81e99a4e89890e80b0b85a0b891e089a080e5a8d1e8eb1e89a889881e99a4e89890e83089a4f766f5a5dff890e20a20a0a20e0a0e291e29a299220a0a20a0bca2e0a2d0a1e20a0a23e01e89800aa5defd1e8a72f1e80eaa0e8d8986fe50cc68050599d0e86fe790a0a3765f5a1e386fe86fe0e28a8a366a6a2e30e86fefb3e9d86fe0e7a997a32e05a2e30990303006a6a03e3fb30fb3e92200e25001e52e02b2b00eac00fbcbcb0caeaeacaca2e0ca0aa8af0a70a0a2ffe9ca1100110,0xe11e4100e199896f0100aacf11009e41e64a660eea64840e80e40e8ca0e21e84e42858fe858fe0e8d2e80e58fe858fe3382e6a2e20e83e58fe858fe5f0f831b22840e8488440083b3382e6a2e24e891e483022840e244ea2e41aaaa49a994eaeaae436a4a3a53a5eff21c853a8833d6a6a377a9bf6a7760e35eef336a6a388388a8a39302fe2e32e6a36a6a81e3d6a36a6a4a4a0e6a344a0e35edf330e4a329a9a1e4a2e30e6a4a4a36a6a4a1e3774a4aea0e4a144a0e15ecf1e1d4a129a9a1e4a2e19a991ca11896f4a1caeaea2231e23a53a3a3e53a6003a2b2b3a0eac3a3afbcbcb3a3aea2e3aea2e3aea8a75ebf6a1a4a11001011a6a1c01011caa8f6105eaf7a6ad1e6aaa9f87a1b867a1b7a7aab0e7aaa7f7ada0e6a3e7a1b67a7ada5e9f7ada6a6a8866d6a0e7a1e4a7a07a07a2e0ab7a00aa6f7a007a03e7a2e05e8f7a04a0e0ebd4a4aea4a4a14a4a113e4aaa14a4aaa5f14a4a14a10e4a1144a0e15e7f114a4aeaea070d1e3bd2e3bd3b1e1d6e10fee52bac1e2b2200e2110012210e01e202e12a2a203b3b20011e0522aa2f2c62e2c8ecf72af2c5e6f266f2c996a6a62ca9af9a9a2c6a4e2ca95f2ca93f2c6a6a2c20a0a25e5a3e9bdfebdfe26afb20e5a2aa1f9e93e20a0a29a8f8ebf76bf729f1e5a5e5f5a2dd21e92cfe0e2a9cf1e40fe29a7f76af40fe5e4f265f0e2eb0e2a99f229a9a228840fe40feaba,0xc1e9bcbc903e901e91ebc6e090e10fe1efc0e10fed3eaa99d10fe0e92ebc99bc3a13a1aa600f9fc10fe10fe2efcd0efcdaa0efc99dfc90afeca19adf255fef6ac0f250ea8a99d1e0afe997a0afe39acf0e35fdf330afe0afe93390e0afe363abff34e0afe32e930e90afe0afe0e7a0e497a4340e35fcf0e33e4343ac1f433abef43e343432e930e94630e6d6625b5b62e52e6146611660e1eaca7e505b020d0e302e533d0e300fb0300d0314a2e1001e50e02e55fbf5598c2bbbb2dbb21cabaf1ca2bb225faf28c8c99d0e8c1b71b76a8c1b1babbf1b60e8c1b1bab9f71b2e8c9ab0f91e8c795e8c1b1b72cf1b1b5f9f8c1b8c1b0e970e98c8c92e8c1e00e8c00ab8f8c02e8c9091e8c094e8c1e05f8f8c08c2e00e942fed00ab7f1e9b0e42fe3e05f7f9b0e02550e05acac5fbfb00ecb00ca00e51e0caca0054c60e0552005ac050cb0fbab6f45ca5ca1e0ca5ca5070d1e5ad2e5ad5aae1aeaade57eaa8c8c98c3e13a3ad3ad18a13a1e11e93a113a3a0e15f6f112e91d1d1e1998a3a2e1d1e1866aab2f66a66191f5f4f277f6aaaff9a9a0e6191fabab6a6a6aaef6aabf696e60efe0e8a9cf8820efe5f3f276f829a9a0e20efeabab0e8aadf8aaaf0e890e89a29a25a0e8d3e8ab1f7a85a5f2f8ab0f1e89878a8a4e878aa9f0e84a880e4a8844001e80e4a84a2e80e4a84a2e80e9d5e04afc4eaa99009d00112e011e05f1f,0x2eaea0e213a3a0e2caca22ea2e8afafa2921e9a1e2ac7f1e210e28efe6efe213a28a67fe24a4a1e2ca0e2ad0f8a2e2acdf21e8ad7e6a2992ac6f2e921e6a228dfe7a74fe7a1e8a65fe8a0e6a20e920e6a2acff8a3e6a24e96a2accf1e6a20a43e0a19fe9dfe1e0aac5f0a90e0a0e411e0a19a990e0a8a8a0a0a4110a0b0aab5f414148a44ca2e0a4113e0a0eeb449a4eb44118a7e411ebeb3e4111e8ad8a2e5ad8a0e5a1e2a5a12eaaac4f8eaa101fe101fe10e5a16e8a19aef1775f10e5a1aaaa1ab4faa11d11a9fe10ad0a0ad0aebeb3dfe0e0aac3f0a1e1d4fe1e1ab3f0a1caca18a8a1cad4a4a118a0e1a9fe119a991ca10e8a1caeaea0a0a44ea440a111a1a1e0a10e0a10a11aa0e1d0e0a10a10a13e0a110e41e10a1eaea0e20e42820e4a007e20a25e86ca6cccc605f2868a8a0e6ca1e6bbbb2692e6e4fe0e965a5a604f9222f28a8a60e5a332e62e96931b1b32e0efe690efe0efe0e91e63e426060e5a3365e906930030efe4a1e0efe90efeaa603f4aecec4a4aececaa44eaea4a8a8a4aea9918a8a11e913a3a1ea4a0e8a4aea201e200e20080e22e0220ca5e0ca00ca1e20a2cc1efa3e822e80e210fe2bbbbcc602f82bc20afa2fa29bcac7f282fcca3e10fe5e5a9943fed3ebcdbcbc5aac6f10fe0e9ab1f3e9ab1f0e91ebc10fea28f1b31b35a601f267f93ebc993ebc1e9bcbc903e900e91ebc4e093ebc995eb,0x61df0afe40afe1e491e0afeae7f0e4ae3f0e43e0afe49a4499114d0e9d2e4a2ef3e4aaaa61cfaa4944fc11fe5e4aaaa99caca4ddbd44d4db29a9a40e111fe11fe49a99415e411febe49a4cfe44243f244d44aa9b9b44d9b9bdbd949449a44cfe44d44cfe18e4ca5e461bf9b498c8a29bff77cf2d428aaddfad7f1ca29c1f2261af28c8c99d4e8c791fe8cae0f9befadff77afadef2e8cadcf7ad9f2e8c9ad6f91e8c798c8ca2df8ca2af9c0f72ef8c8c619f8c614f8c8c0e970e98c8c92e8c1e40e8c44adbf8c42e8c4491e8c498c8c1e4618f8c48c2e40e9d442bfead8f1e12617f0e242fed4a4aab7f3e9b0e42fe3e4616f9b444a29a9a0e4a11efe1efe19a9a4a0e91e4a11efe0e4a14a0eca4a19cfed0e4142441aa414949aab6f8e4ca1ca1474d1e5ad2e5ad5a0e71d4410e5a11aeaa441410e410e5a17eaa5ad44114d1e41e5a0eaa1440e5a0e144a2cf445a5a5eaa10eaa4d9d0e4221f4e4a2bf1e4615faa491e414411941efe44a4a1d14a4a17744112e4141aaaaaafe1191e4141aaaa993eca8a28a8a4a20e18a0e12120e12e214a4a0020e12e28a8a3e105059a9a2c2cb4fe9a2c9a9a2cab2f2ca81f2e2c9a2c62cac8f2e2c0e9aa29f2c60bf2c268f229f2c2cac2fabcf2c1e9a2cdd2c2c6d61e5a92e6a24e91e22e40e5a468fe5a6a6a420e426e6a2e290e6a4420e4a1e22e44a2e20e9a21120eaa229a22992e,0xafe0afe90afe0afe0e41e0afe1e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 := dS 772 [0x823b5412a07483823951073823950810738239181063823958106aa3825106239512a0648385b2541008385b254081008385b2184107385b25841073817d25410738254118d075b25412a07483828c5410083828c540810083828c1841073828c58410738223d510628c3b5410728c3951064838231841768382341074823b354074823b354100823b354080723b318410723b358410723b377d5410084823542a072354082a0723540812a0082318412a07231ad412a072358412a0748239351072393508107239318106239358106aa235106485b235410085b23540810085b231841075b2358410717d23541072354118d0728c35408100828c318410728c3584107223d35106393f235410723541272f07103f2354107da2f2354107193f2351062354a7d16de008093f235106d83f235410723541c83f0722855a1064822855a10748228a1d410761d2285410724c2854107482285408170b22840810769228541076922854081008228541e90722854081e900868228410648a82284107a822840810722898410648eb2285407eb228540807eb22854081008eb228184107eb228584107f9deb22854100833e228541072cbd285410722854140d7a00848228547a0722854087a07228540817a00822818417a07228ece417a0722858417a07eb25417a07c4e22854107e33f228541074b228540810084b228184107,0x38d0d25410738d0d25412a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2796 2751 [0x9ad2afa0e5a6e4fa0e9afa0e9afafa4e2a5efa99afa9c5f785ffa7a4fa2a628fafeffafa8e9a91e9ad27e5a993e9a2d1e5a2eb9abe91e9aa33f29c4f8f5f783f72ff1e5a627f5a2dd21e90e22e423e44a7e20a0e2cc8e2e4fe2cc626f2ad7f0e24a22ca2ca2b2fe9bffaf7f20efefa290efe2b2feca89fe28aca8aea1e0efe99d1e0efe0e9b3fe90efea32f0efe625f9ad6f1e0efe994e0efe9a9b3fe79befaf6f73e0efe40efe0efe2e40efe0efe4e49a423e5a1e94e40efc0adaa89fed48a774a4a10e4a144a0e1624f1e1ad5f4a129a9a1e4a2e19a994a4a111efe4a1e14ddbd443a449a133f44113e4aa9b44d9b44949a1e4133f2e4623f9b2e4fcbcbc1efabc9bcfc89fefc241e24221e9b0e22e40e2caca7e2ca20e10fe220a2cc1efa2e2b2fe221ecc0e210fe2aeff77cfcc622faebf22bc2bc0afa2fa29bcac7fb2fe2fcca3e10fe5e5a99dd3ebcdbcbc5aac6f10fe9b3fe9b3fe0e91ebc10fea31faeef777af75a621faeaf93ebc993ebc1e9bcbc1e40e91ebc4e493ebc995ebc1e9bcbc1e41e91ebc6e49489fe4d0e9d6e4fc4eaa91e4ddbd441a4413fe13fe41a1a5e419a9a2e4d140e11fe449a991e411fe440e4a774415e41410e42e141410e40e190afeaebf4129c3f4161ff8a2ae9fae6f414ea7799d0e0afe799aeaf77a2ff779c2f0e761ef770afe0afe97790afe0afe0e76a77ae8f7ae4f74e0afe79799,0xbab00b0ff3b07e6a0881e06a083e00a0d1e3bd2e3bd3b1e1acaf6e105ee55b5b7e52bac1e2b4630e6141e55b8a8a62e52e6caca61e1ca0e5ca3e7b553e7bcb4acb4a4afb4afb4a4a14aeacaeaca5e5770074a1e058a8a0e05acac5fbfb00ecb00caca00e50ca5caca57700741e058a05005acac5fbcbcbfbca55ca5caca56e2a5a5a1e2a5a1aeaa9e51eaa9e2b7eaa0e1ba1faba1aba3a01633f6e8a3b3b1e2a22e8a6e1de5de2bac2e2b0e8b0e68b8b1e55b8a8a3a3e5fbcbcb3aca3a3a1e1ca0e5ea3e7b553e7bcb4acb4a4afb4afb4a4a14aeacaeaca5e50e2a4b0bfbe2a2afff1e2a219b9b1e14e9b1e2441410e411d11632f141410e41241e24224e4b0bf243e2a244b0df26e41241e24224e42442d2a20e5a229a25e4244774414416e4141418a8a40e1aa0e1632f1441410e40e18b8b443a421422e4aaaa44d142942210e4ca44223e4224240e25e40e8a22d8a5e4220e9a224e2a6e29a29caf79cf27adb22a62ffafef223e9a4b4b7a4b11219c7f2e162ef11fafa0e29a9a19a9a14a4a3e19a9a10e911caca11dd1e17a4b29c9f2262df7b27b7b42fa2d7b7b441ffe2443e7b44d40e7b94fa2fa9a42447b4e424e462cf7b4fafa22ba2baba1badfa2dbba29c8f2262bf00ee2ab4fe2aafaf2caf2f2c5e2aa34f2a9c6f8f7f78ef730f2a2a2c2c629f2a2caecfae1f2cae2a2cdd2cdddd9a9afafa9a4e40e9a0efa9a,0x6a6a2e0a6a6a1b0a0a30a0b6a4e0a002e0a6acb06a000a0a0e6a0e06a02e0a6a6a5e03e2cfe00ab003b2cfe6aeb06a06a6a4a0e6a0e00e6a006a4a6a6a7e02a2a1e2b1df0efa1e282a2a9d0f7a9f28b1bf63cf220e2a225a5a1e201fe223aaa225520e01fe2553a3a580e2a882a1efa85a81e2a1e8ad0f0e288aa8801fe1e8501fe2289cff7a8f853a228b1af63bfd3e8a6a8d5e6a0a0aacff8a6a88aa0f6a6a80a0e82e0a12fe0a12fe0a2e6a0a8a0e6a0a2e79cef77a7f70e6a7279f0e6a80a0ab19f7763af0a2e2a2e6a3b4e2a6a7aa9ff1e6a6e2a3b12fe3b12fe3bae2a7a9cdf7a7a6f7a0e6a7a278f0e6a7a7a3bb18f7a7a639f3bd77d1e3d2e3d31e1acef11a9ef5e11e59ccf10ee50e2bb17f7a5f8b15f08a63cf8a50a6a33a0a3a553a3aca36aacdf0a3a7a4f53a86b14f3a50ca8a63bf8ad0a33d2e6aaccf0e0a6a2337a3f0e30e6a398a8a363b13f338a0e363af330e6a9930e8a1e33dfe6a30e3dfea9df0e6a2337a2f336a6a30e6a399a9a360033ab0e3639f330e6a3930e9a1e3d630e63aacbf60e3a54e3a25b5b3a53a2b2b3a0eac3a3afbcbcb3aca3e3aea2e3aea4a5b4a24ad0e34a2e533dcb4acb4a4afb4afb4a4a14a3e15e51a6a10abbbb01018ab11f8abb107a7ad6a7a0e0a7a1e0a7a2e0a7a0a7a0a8a0e0ab10f0a0a27a0a228a2e0a27a7a1bdada0a70a0a22d1fe6a06a6a4006a46a6a03082e0a,0x1ea1a9a1a2dd11aa1a3e11ad91e1a9a0e1ad5e14a6e11e0aeaea1e0aebd0a1d0a1e17b5f110a116fe0a0e1d2e1646f11ebebeaeab2df0a0a8ab2bf7b4f0ab26f10a6a1a10a0a13a1ea0a1a6a0e0a10a18ab2af7b3f13a0a0aeab25fd0a0a6ad6a6a3e0a7a0a7a78a0e0ab29f0a0a6a6a0a227a7a7b2fdada220e0a6ab24f71e6a0a0e7272d1fe6a7a6a22a2a29e1f7a7c2f7a7a2a0e7ab28f7a7a0e6a227a7a7b1f7a7a6a6a2246ab27f6ab23f7a2e6a0e7a6a6a2d0a0ad1edad2edadda02ee17b0f9e1acaf03ee11e0aebd0a0a1e11a1a0a110a0a1e12e0a117aff1e10a1eaead0a0adeb1a6a1adebeb1a6a1ad6a9e1aa5e17bbf4e18a4e1a55f5e17aefbe10eeab22f3e82820e8a2e29d1f7adf8a63ff288260e2b1df8a4e2b17f28a1e2993e290e299229ad0e9a6a6ab4fe9a6a6aaa2f6aa76f2e2a63ef27bf6a6a1f6f9a6a66ab1ef6b1cf2a6a0eab1e6ab16f6ab12f1eec9a96a6ad6a6ad6a6d66e0a0b28005e20e0a266fa84a0a88a8a10a64cfc0afc8e82e0b88ca81e0a0b28bbbb0a60e0a666a6a2e0a6a6a93e0a6a2e0a0e6a0e0a6a6a1e0a0b0a6a1b31b30e37fe660e37fe660e6a3e37fe6a6a1e37fe1e6a060e6a0e67aaf37fe63df27af6a03030a0b0b0e10b01ae0a0e22e0220ea6e0eaea01e20b20e0b3e822e80e2bb0a0a0b824a8ecfa8fa8eb6a4a880aea4e0a6a6a2e0a6a43fe0a3e6ad6a6a0e0a6a2e0a,0xd1ad13a13a199f1e128a8a3a4e116fe16fe12e1a0e3a41b4bf1b3df12e1ab2ff3e1ea16fe3a1ea1ad0e0a110ab4bfb3cf0aea0a1e0b111e0bebd0b0b4e1ebebd0a0a0b112a2a1e2b4af0efa29e7f7bffb48f64af1e2b44fb43f22a22b26f220e2a22ebeb0e21120e01fe2113a3a22aa0e2ea0e20e8a228a1efa2eb21e2a0e2101fe29e6f7bef213a2b47f649fad0f1e2b42fb41f22ea22a98f0e28a22b25fd3e8a6a2d1e6a20e0a212fe0a12fe0a2e6a220a0a29e5f77bdf70e6a20ab46f77f5fe0aacff8a1e6a2b40f0a2e28a1e6a2b24f0a22e2a1e6a27a2e2a212fe7a12fe7a4e2a29e4f7a7bcf7a0e6a7a7ab45f7a7a647f7a2a1e6a2b3ef6a24e2a1e6a2b23f6a2d77d1edad2edadda1e19e3f6e1acef2e1b3bf10ee18a1e1aa0e0aa98f0add0a0add4eebd2eebd2eebdeb0e0a101fe0a101fe0a101fe01fe101fe01fe10eeb1a56f0a0a1dd17bbf0a19e2f17baf10eeb11d11646f1b3af7b9fb38fb34f8a64af0a210a6a1a3a10a3a3a0a0aea1a6a7b8f13ab37fb33f20a3a28a649facdf0aea0a2d0a0a6ad6a70a0e77b7f771e0ab36f0ab32f0a0a8a0e0af5fe0a0a0e6a770aaccf0a6a6a0a0e6a72e0a3dfe6a7a3dfe3dfe7a7a7b6f7a7a2e3dfe7ab35f7ab31f7a7a2a0e7a647f7a7a3e6a3dfe6a6ab30f2e6a2e7a6add1ad1ad13a3a0e129a9a3a2e116fe16fe13a19a993aea2e3aeaacbf0e1b2ef4e1ea16fe3a,0xdd1a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 := dS 773 [0x748e824c34100848e8234081769e8234081008e82341e907e8234081e900823185a1064823185a10761d231841074861d23184100824c31841074824c318410084823184081769231841076923184081008231841e90723184081e900848682340648682341076823408066823408107682add34107a0e682341076823a1e41074cd6823410768d2d234107a9d68234107682a2d34107ebd68234107a8235a10648a8235a107a824c34107a948a823417a823cd34107a875e234107a82340813c748a8234081769a8234081008a82341e907a8234081e9008a92398416239840816239840810768239841074823984107b4d2398106bed23984107c9d23984107239863d410765e2398410723585a1064823585a10723dbd41064823dbd410761d2358410724c35841074823584081769235841076923584081008235841e90723584081e9008c8234081638255a1064838255a10748382a1d4107483861d25410083824c54107483824c541008483825408170b3824081076938254081008382541e90738254081e9008483821841668382410648a83824107a838240810738298415382984106483823b5407483823b5410083823b5408073823b540810083823b1841073823b58410738277d541073823b77d54100848382542a07483825412a00838254082a07382540812a00838218412a073821ad412a0738258412a07,0x48e8235a10748e861d2341008e824c3410]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 2898 2841 [0xa9edf7caf2a651f3efa70fefafa0e9a0efa9a9a7a7afa0e5afa7a7a1a1afa1a991a0e9afa0e9afafa2e2afa9ecf7c9ffa7a1afa2a650f7efab5fffafa8e9a90e114f7ad70fe9a9ad1e114f7a9ebf7a7c8f7a114f114f7a7a64ff7ad7ad7a01eeebd2e2ad9e2a7aebeb3e2a2d1e2a2a57f2e2a7a29eaf7a7c7f7a2a2a7a7a64ef7a27ad2902eeeb0e2b5cf222e0a0b0ab59f2e0a220a3e20a2e20a2b5bffa28a4a4a20a10a6aebfc0aea3e23e0aca20a0a0b0ab58f0e23e0a220a20afa2eb6a28aea0a220aea0ad0ad0e0a6ad6a6a0a94fe0a0a8a8a0e0a6a2e0a0e6a0a0a0b0a7b57f0a0a6a6a3e0a6a6a0a0e9dfe6a7a2e9dfe6a6a0e37fe7a1e6a9e9f7c1f37fe64df9e1f7ab56f7a9dfe1e6aacfe2e6aacfe6a6ab27fdd1ad1ad3a9a3a22e1aa13a0e13a3a93a9a3a0e164cf13a3a146e10a110b0a0aea1e0a1e2b55f220a2b51f0a0a0b0e0a2b44f0a1e20a0a0e2eaea7e2ea8a20a2b54ffa2fa20a2b43f0a0a110a6aebea2e0a220a20e0a0e2b50f0a0a0b0e0a2e2b42f0a1e20a0a228a20aecfa2fa2eb6a4a0a20aeab41f90a0a8a8a0e0ad0ad0a0a6a6a2e0a6ad0a3e6ad0e6ab4ff0a0a70a0b2e0a0e6ab40f0a1e6a0a0a6a3e0a6a6a2e0a6a1e7a6ab4df0a0a7a0a0b2e0a0e6ab3ff0a1e6a0a0a6a3e60fe6a6a2e60fe6a1e7a6ab4ef7a7c2f7a9e8f7c0f60fe64bf60fe6aacfe6aacfe0e6ab3ef60fe2e6ab30f6a,0xe0ab300eafe3003030309006b6b04e6b081e00e6b00d6b06b6b0806a800990881e06b080e09a9a0220e9a1e01e9a0e0d9a04b4b32e4b8362e3664f334b4b233e4b3361fe3e36a83361fe4b339936a6a81e3b77f34b688663fbaba08d28baba0203eba00d00eba301eba0200eba8002baba223e0662fba0ba022baba3badb76fd21aba622661f7e2a882822e82829f7f6901f7eaf7e9f62dd21e2ae0fe2a288209ee9a00ee8a7a7a1e2a205ee18a03ee12a2a1e2b6ef0efa29f6f7e0fdeefe5e23e2a227a7a0e212b71f1e219a9a1e270fe229a29f5f7dff2a65ef5e29a27a7a20e5a229a227a1a1a2e2b6df7def8b7c7ceefe17c7c7a213a6b6b1a6b3a13a23a8a3a13aaaaa3a3a113a3a93a0e28fff2e3a40e3ad1e3aea1e3ab6cf0e6bd7ddfd2d6b6b1a1228afafa229a9a229bfe7ffe8a66fe2e28a8a2ca6e20e9a222e2a29f4f7dcf27a1a22a658f7e2b5ff223e9a7a4b9f3f22657f7b7b3a2fa2d1e7b13e7b3a3a13a0e7b93a1eba0e1aba7b7b0e3a733f3a3a656f7b1a1a3a46e3ababa1badfa21aba9f2f22655f1e8ab6bf9e9a29f0f9eff8fef7d5f7d4f732f1e8a653f8a0e9a2b5cfb5bf2b55fb54f2b4af1e8a2e2b3af2b2df20e9ad1e8a29a292eb9a70fe22d2d229294fe222ad01ee2a9eef8fdf7cff731f1e2a652f2a2ab4fe2ab5af6ab52f6ab49f1e2a6ab39f6ab2cf6aeb2ab64fae2adddd6add6a9a9afaf,0xebeb0e9a34e9a66e73fe2b9cf629a9a232273fe22b97f1e73fe88282eb22eb0e8282e29fef6903f808f806f623dd321e73fe672f73fe2b8ffb8af2288223e2a226e2a0e27e2a0e22ab5ff222a2aafef4e22a2a29fdfdefe23d32a671f9a9ad862a2a663e9a8b96f2ab95f2e2ab64f9aec9a9a6a2c6a2c9aa36f2a670fa59fb8efb86fa38f1e9a336883b333b9a9a988939fafd39a9a229a0e29a9a2e270fe220e9a297fe75fe2a64fe57fe229a2d3b23c3c322fb3e232d32d2a2ad20e3bdd20e2ab63fb5ef7a7a2a7a7aafdf27a27a3e27a2a2a7a7a9fbf7a801f7a27ab85f1e7a223b3b3c3b3b2a3bd3b0e3c0e7a3bd0e7a66bf3bd217cf0e2a59f0e2b62f1e23217cf66ef23233229a2a51f2d3b20e35fe5e235fe2dd1e3d7c7a31e7aafcf82e3800f338331e80e39a0e3dd30e9a0e335fe0e366bf3335fe39880e3dd35fe35fe1e31eedfe9faf9a6bd1e35fe3d35fed33d6bd35fe33b61fb5df1a1aafbfebd8989d983a35f83902f7fff35fe66df0e838388d21e3a38f2237a1e21e30e2305cf239a3a12f3d333c3c30e23923ebeb21e300ee2a23b8e2a8800282825e2a029f8f007f2f0e0d7a0eafe3b2a2a022802201e202e21e0201e2a0b7ef2e22e00e2a0b7cf0dee2a880028282e22a2a021e00e2a0668f2a2d022802201e202e21e0b7cf20e0d2a00e2a00cb2e22e07c7c0e7a447a03007f1f01e30300303009a9a1,0xf8f1e80e2c62c626b20f2c662c687f2c23bf90e60e2c643fe43fe60e9a666a63e2c6d6d0e6ddb6afb03f6656fe56fe686f56fe685fd4b4ba38f63afe2afe61e56fed2cd6ad6ad2c66334b4bbaff6ba6f6ba6f55fed6b69fb02f66162f684f9faf0e6d0e643fe43fe60e9a6605df66d162f60e55fe66d2c66d6a6655fe0e6ddb68fb01fa59f9a9ad63afe2afe61e55fe56fed55fed2c6a6a2c6655fe55fe683f55fe682f66b9bf1a5c5cba6f56fed6ba4f6d6b67fb00f6616cf681f32e6d643fe9a9a604ff6616cf56fe56fe62c6a6a656fe0e6fa2a0fa6e7a0efaafff4400fa0e3bfafa2a0fa2e031e3b440fab9af1e3bfa2a8e3b00fafa01efa1e0fafa0fafa01e2a1efa2e02afa01a4030fa2e0abab003b3b00eb1a0091a0fafa01e1a0e0b99f1a03e1a062e09a9a1e09a9a002e9aba3f06e9a1e00e2a003b2a2e1a9a2e067af2a00e9a1a01a1a00cb2e9a001a2a2a0e1a0e9a1e01a3b3b1a0eab3e1a0e9a1a03e1acb9a6d9a69a9a1e0b7cf9a63e9a1e01e21e9a0e09a9a060dfe0dfe677fb9ff4b39a1cfe0fa0dfe9ad1a31afa1e00e14df1a1a3b1a14df1a40e1a0efa1e01a1a676f14df0e1ab9df1a1dfe1e1acb1a1a00e1aba1cfe32ad0e6675fb9efd9aba1a1e2a1e9ab98f2e2aec19feec19feec19feec19feec19feec19fe6904f809f61e2a673f2ab92fb90fb8bfb82f19feecec19fe57fe9a9a3b2e9a0b8f3e9a,0x845f73bd77699f3b0e2a228822a2a222a0e2bcbfbc7f2e2b6ef220e2a2a01f848fd698f223e2a0e2b9af4e272bd1f233bc6f2e7c80e3844f0e3880e7c6634e7c0e3699f330e7c39880e3bcafb6df2847f7c28b7c7c698f77c7c3231b1e6bbc5f6b6b0e8b231b1b15fe21b1b8a1b31bab31b1bd3b1b231b226a81b8920e1b21b90df0e1b8822bc9fb6cf6b20e6bd822846fd6b6bb99f3220e8a284fe68e2692febd0f28a6afe8a257fe2e257fe57fe22bd0f4b33bc1f2e4b8362e3693f334b4b233e4b3302fe3e36a833edfe4b339936a6a81e3dbc4f34b688692f7b7b1b8d28baba1b233eba1b1bd1b0eba31b1eba1b2bc0f2eba81b1b0e21e61b1b691fba1bba1b22baba3badd2bc3f1aba622690fae2a21e9aa3af2e2a68ef2a28825e2a2882bb7fbb0fbabfba5f9a84fe9ad1e2a2e2d2d23e9a84fe9a63e2ab6bf9ab22f9a9a82829aa39f9fff90cf82cf735f2a68df0e9a69a9a669a9ad2ad2e2a2c6a6a2cd82efd8bdf0e9a2a84febe2a1e864e2a86dd61e2a68cf2a2882b9cfbe2a62886bb6f6baaf6d9a62e9a66e2a69a9a628662c6a6690bf82bf66dd62a68bf57fe9a68e9a22b21f2c60e2cec9a9a2c62c6a5e2c68af26af2c2cdd2c990e6a66a66a6a866aad4f66192f689f27df6a860e6a0e643fe9a9a605ef66192fabab6a6a6d6d0e6886a9a6a19fe62c6a61e131f6aad3f66131f131f66131f688fd6a6ad6a1,0x2a2a1e2a02f856fd6a2f1e2a2e21e2a2e272bd7f23b222a2a0e2855f8b7c7c6a2f7c77c231a37c3e6b1a9a9a30e6b1a1a3b6b1a1aeb0e1a91a1a6b6b90ef4e1a0e6b1a9acb9acb0e6bd82854f6bd6b3221a6b0e4c99fe8a95fe9a9a4e20e9a2e21e9a4c2269df4b4b37b7b1a2829ababa1a233eba1a1a3b1a0eba0e1a0e21e4c1a1a69cfba1a220eba1e1acb1ababa1a22baba3bad4c2269bfba2baba1abe2a2bc8fde2a8828282824e2a2a00f7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 := dS 787 [0xf107c1e2355a107c1e23ac4107c1e223e541074823508e10748a7e354107485fd35410761d23ac410795d2355a10795d23ac410795d23a1d410795d61d3541074823589d10713d2351064813d23510748b43f2541074893e25410724c355a10724c3ac410724c3a1d410745d23ac410745d4c3541074823579d10748216e5410748237e54107a9482355a17a94823a1d4174812d235417593f235106493f23510612d23541612d23540817482355a08174823ac408174823a1d408172355a0810761d235408100824c3540810080b2340813c7480b23408174823b94081724fd350810767d3540810767d235408100891e35408107291e35408100872d23b9410772df9d254107235408128d3c08215d3b94107215d54128d07dfd23540810082301e540810080ba4d234107a4d23b94107ead235081079ad254081072e8e54081076923540813c086948235410086948235408108690b2340810086923b941076923b940810086972d2354100869215d354100869a4d35410769a4d2354100869235408e0d00869239be408100869237ae4081008244d540810769244d54081008275d540810769275d5408100823521d10623521d0810723521d081e900885e234081e90082374e4081e90080b2341e9070b234081e900823b941e90723b94081e90086923541e900883d23b9410783d3541e90783d23541e9008e8235a106,0x23ac5a1064823ac5a10723a1d5a1064823a1d5a1072afd355a1072afd3ac41078de2afd5410748235693]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 3034 2248 [0x286886cdfb9ff4b4b9a18fe1a28bdefbf4f0e4bbc1f4e4b226a07f86ff64b4b6ccf4b6c3f4b4b225e4b5c86ff2e4bbe5f4bdbf0f2beff6a6a8becf0e2db77fbc4f36886cbf0ebabe3f286caf24b3880a89ca8ca88ca6c9f20e689ca83a0efa1e2662552e2d21e6bb2fa28bdcf2dbb166f6c2f13d1621a23abdaf34b0e4c6c8fbbbb9a4cbeefbeaf34b6886c7f0ebafa2834b4c0dfe0dfe6c6f4c0ffe1a9afa0dfe0e20e40a20ecc1efa291e2d0e22ecca06f86ef4545cc6c1f3da0affafa6c5fd86ef42fa1e8d88780e143f1e0dfe831e86a1e889af5e8a05f86df8143f3a8143f6c0f883dda09f0dfe0dfe6c4fd86df3a80dfe207006fe9e3bbcef2e3bb7af3b5e1b07fae105ee50baba0e00ebadba506fe5bd6fbcdfba1fb79f3bbe4f1aba1abe2fbdffbab6ffb06f1414bbbb05051c1cbbbb506febe8fbe7f1abe1fbb0bddf06febbbb3195fd4cfafa6bff0eba1ababa4bbadfad1aba6226bef2ba1a231a1a617ef1aba1a1a3b1a17ef1adb0e1a0e21e61a1a6bdf17ef1a22b9df1ad1a1aba1a22ba18fe32ad6226bcfb9efd2eba24b5ebadd0eba3dbabc0f2eba8282baba221e6baba6bbfba6b8fbaba22baba4b2adb76fdbc3f1a6226bafbb4b534b2bba4fe0eba1a43a227c2662e20e686cf7c6b6f0e26627c4b4b6e24b2a1fed0efa662e2dd662a1fe2e23a1fe5366a1fe6b5fd00ee2ade7a73b31e3b28821e2ade3b2,0x20e9a1e01e9a0e09a09a9a0229a1e01e9a0e09a00e20e02a221e2a1efa23b21e2a1e2b0bf3e200e6fe86af0505dc3fe37c4869f50668a05051cc3fe1a6b2bbbb08a021cd82bbbf6f09a6d9a62e2a6e0fd9a62e9a0e6867f1adf6dff5e9a1e20e9a0e2a284fe64e20e6864fbf4f22a6def0e9a257fe1e257fe220e86866886683b1e86a2e288c01f88ea1e85cc66874f853a228d6dbf0e8686680e155f8866831e86a2e288c00f88ea8866873f853a8155fd2836abfff3a6873f853a8155f6ddf2861c85081c6dbf80e2006620ea0fe22662eb1e26a5e2bbbb0101a0fed1a6abbbb0101a0fedbbbb0101a0fe6dcf222c3e8280e2a0bf872f60fe6d9f0e822e82828282eb2e82822662cc6d8f2662dcc2e2dd3e23a223a3abfdf22d4cbcbc2663e28225bfe26620e37fe3e266871f37fe6d7f0e282bfcfbfbf28cccc1e86688ccd866cc11e28cc6d6f119dca16226d5f61c250229d61c25021cd6226d4f221a1a26623b3b20e3c22922ebeb1e1a22660e29acb9acb2665e6b6d3f2254fe2662bf9f6b20eba3e2bf8f226a6a0e2ba1e20066226623b1e2d5e2bbbb00fe5255b20500fe2b00fe2b1c1c0e2626620ecc2266291e2d22bbbb3abf3f2bf1f5b23a2cc6d2f223aca3aca0e2006620e141f22662eb1e26a5e2bbbb141f101141f6d1fd4b6d0f9a4c4abedfbd0fa03ffbfe54b4b35d08a08fa2808a8a5bf4f66cef58a08fa,0x203b3b1e2110e02202e20020e0c1cf9b00eab0032e20e02200e20020e03b3b00e3c00c16f2e20e02200e21e024e011c15f00201e200e21e020e05500ac9b05d203b3b1e2111e05070c08f1e3bbd3f2e3bb7df3b1e1b0cf6e13e55b5b7e5de2bac2e2b6b0e0bd8fbd2f00b73f400883f00d0e0c08f0e0c18f6b03b3b1a0e4112e02b2b00e09fe02b801e83e02e80081180e01fe886a88ebeb82e01e8ea201e23e04e20e0c1af9b00eaa00c17f200e93e0ca3a3aca00bd7fbd1f00b71f401082e08a9b001100fa0801800d9b08800d9b0e080e06b6b04e6b081e00e6b00d6b00fa0806a800dfa0881e0fa080e01ab99f001a403022e03c3c003b3b2e1a0eb1a0091a02203e1a0e02202e21e020e0c14f9b00eab00d20c13f206a6a21e02200e20e0226e0c12f3a0d00201e200e21e020e05500e305d20331e2111e05201e200e21e020e05500eaa05d200e900ca111e05201e200e21e020e05500e3056a20331e2eaea050e0d0051e00e8a1e4a1e02e8ac10f08a5e09a002e9ac0ff09a1e02e9ad00d8a00e8a009a9a00d9a2e4a2e08a06e8a3b3b1e2a3b2e8a6e1de5de2bac2e2b6e8a3b3b1e2a3b2e8a6e13e55b5b7e5de2bac4e2b1e8aba3f6e9a1e4a0e8a4a0e9a4a1e00e8a06e4f8a1e9a4404a5e8a0e9ad9a9a4add4ad00d2e8a0e4cc07f4c1e9a0e4c4abfef4c4cbf7f04c8a6e3f4e9a4c0200e21e03e8a1e20e09a9a02,0xee2a23bbe2a8800282825e2a02a0ef00885f0e0d9b0fefed2fa022802201e202e21e0201e2a03b2e22e022a026e3b0e2b9af3b3bfa22a2a3e7a0e2b0df880028283e22a022e031e3b2fa022802201e200e21e0203e2a2e22e040e24221e480e22e458a8a1e22e40e05052241e25e80028281e24e4002800e200e20e10e20e0224e0c22f20e0201e200e21e020e05500ac9b056a203b3b1e2eaea1e0500e20221e9b0e20e0220e001fe9b02a203b3b1e2050e0c1ff005220221e9b0e22e0220e0c21f9b00eab00eb0e20c20f0e0c1ef0e02200e20080e20e0224e0d20e0c1df00201e200e21e020e05500eaa05d200e900ca111e05201e200e21e020e05500eaa05d200e900ca111e05201e20221e9b0e22e0220e0d9b00eaa00d200e900caca00d3a3e07c7c02e7c2200884f1e0fa0807c7c02005e7c00fefe7c00fa0208020e00e200e20020e039b02a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 := dS 24 [0x51d2351064851d23510748ec2355a1008]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 2660) (nx := stop_x_6) (dH stop_P_7 3109 72 [0x70c09f1e3bd5f2e3b80f31e1b0ef6e11e5a0df0eee50e2b4b0e0bd9fbd4f00b75f9ba0ff003e9b09bc09f0e0c24f4b00e32e9b050e0c19f000e5008a9b059b9b17fe03c23f3b09fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1923 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[1,0,2,5,16,3,4,7,6,8,12,17,18,10,13,23],[15,9,14,20,11,22,28,21,19,27,30,32,34,25,43,41],[36,31,38,39,55,42,24,48,37,33,52,53,45,29,66,59],[74,26,54,76,46,70,81,109,62,78,79,77,64,131,94,103],[65,93,111,85,105,67,80,106,135,95,58,89,87,101,124,84],[108,118,133,145,141,132,102,134,143,97,51,92,144,60,123,110],[163,128,160,120,249,207,116,126,104,168,119,72,138,151,174,230],[83,49,113,150,115,129,166,149,75,248,82,217,185,191,303,139],[299,184,114,155,328,159,173,170,198,167,235,125,177,257,117,183],[215,2214,2063,976,219,1667,1079,977,2258,273,1168,1072,1158,1167,2061,1216],[1215,238,2110,146,829,603,206,1169,2064,2021,1899,211,1159,209,253,472],[1991,2202,1164,2234,1965,1170,1166,50,1668,1163,1618,229,1727,1183,1073,1173],[1726,73,1928,221,210,1358,1357,2268,2062,176,1782,1077,1074,1784,1783,828],[537,1080,1051,1052,1172,1160,224,203,239,1171,2226,2277,316,337,302,193],[1239,1302,1609,1446,1611,261,1447,1612,1448,1608,714,713,313,2085,202,1289],[1339,1081,1533,1328,213,2174,1278,1607,1610,334,2067,156,1082,169,181,182],[314,1083,1746,178,979,1274,1140,1135,1128,1125,1136,1113,1103,1098,1703,1094],[1099,1137,1141,1134,1139,1133,1109,1945,1142,1715,1146,1148,1108,1176,1107,1102],[1188,1199,1177,1189,1200,1622,1223,1224,1078,1178,1190,1194,1062,1031,1028,1025],[1020,1017,994,1713,1201,913,1205,900,868,1217]]
def stop_d_8_0 := dS 782 [0xe862310662318106a8623106623581063862510638623510766d6235107623510bdd762285106622835107ba6235107596235107623516a076289351070a623510716d623510762351092d7649235107786235107886351068862351076351706623517076d82351076b6235107c7d6235107623510bc791d6235107b8623510725d6235107623511a0710d623510746d6235107d1d623510762352d510786d623510748ab23541008a9ab23541008ab2354103c08ab2354081008ab23184107ab2358410738ab254107baab254107ab623510727fd3541072e1e354107235415ad07285d35106484a23541008a94a235410084a2354103c084a23540810084a231841074a235841074a22854107594a2541074a0a235410084a23541092d084a78235410084a2354170084a62351074aab25410723e7d541072370d541072354181d0748232b541008a9232b541008232b54103c08232b54081008232b184107232b584107238b5410720d235410723c6d541072365d51062282b541072892b541076232b5107488a23541008a98a235410088a2354103c088a23540810088a231841078a23584107388a2541078a25416a070a8a235410088a23541092d08788a235410088a2354170088a62351078a22b5410755d235410762d23541072354103d07]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1923) (nx := stop_x_7) (dH stop_P_8 449 6027 [0xe5f71e0f0e790e71d4f0e71c3f1eea0e79b0e72e0afe3e79a7728a8a25e3a1e7d2e7d700ee13a1e775fe0e1a80e1a1d3f0e1a1c2f5e3a5e70e1a2a0e1a2e2adce2a42a2a1a2a1a1e2ad2a0d0dce3a1e7d72e2a2e7d706ee13a1e71dff2e1ad2a1a1a1cef3e3a6e71a1a2a1a1a2266ba0e637eba881e65e5341e3665a5a43343e57741a0e42a2e4d34331e6552e33e50afeba58a8a662a1eba1a1e8a01eba1e3ba1e34ba3d0eba3ba3ba005e5300e36d5d66ba60037eba3ba3ba005e5340e328a8a41e343e57741a1a40e2a1e4d34ba8aba25ad1e52e355d2e50afeba55a5aba5aba1ababa2a0eba0031eba2e31e8f33eba3ba3d0eba005e5300e367a6d1e5d2e5d514e3a113e3a4e3d3e32e3a01ee32e3a1def0e3a80e3a1d2f0e3a1c1f0e3a9b0e3aac1e3a0e33a3a0b0e3a1c0e3a07a0d5e3a1e7d2e7d2e71e2ad2a2adbe2a33448e33a1e70e1a1ddf2e1a1d1f3e3a6e71a1ad2a1a2a2a1a1a28a8a24e3a31e7d2e7d1e7375fe8e1ad7e1aba33ba33ba3ba33a3a33d3ba3ba31aba3dba1e3d8a1cdfbad8a1cffbad3d4e3a333e74bba1aba2a1ad2e1aba334ba4ba33d5a0a5ad0a4e3a31e7d2e7d1e73d6e1a1cef8e1aba3ba3ba33ba333a3a33d3ba3ba31aba3dba3d5a8ba85adba6e3a333e74bba4e1adba4ba334ba4ba33d08d80ddd0d0dd02ee3a1e7d6e74bd3e7d2e7d0aee1a0303403340300300331e3ad3a1e71e1a,0xaead9a06fe0b06fe0b06fe0b06fefbfbeaea0b1e2a216fae2a4343434343430b1c331c0b1e2a69c64a5e3a1e7d2e7d2e72a182a2a1d2a2a1d2a2a1d65e3ad3a2a3a5e711a1ad2e1a36e71a1a2a1a661610e611e3a205f3a1e71e1a31e1a0d0d5e3a1e7d2e7d2e70e2a0d2a0d6e2a3a1e7d2e1a11a1a36e71a1ad2a1a1a01011e01e3a204f3a1e71e1a31e1a0d0d0ecb5d1ecb5dcb1180e1d0e1d0e1d0e150e19b2e1d2e1d1156e1441e1440aee133a4e131e3a22b1e22b224e60e201e21d7f2b201c9f1e2b882e2004a0e28a23320e3a220afe22770e21a2a0e21a1a034421a221cdf20d221a1a08a5a1e8a24fe45fe0e8a1f8f7a7a0e8a7a1e8a0c8a1c8f2e8a90c0c8a8a7a7a0e8a22e8a0afe28a0e78a8a1a8a8a2a2a8a8a1a3448a1a8a8a88a8d8a8a1a1a88a8a660e8a61e8a745fe45fe8a8a0afe45fe45fe8a8a662a1e8a1a0e8aae6d8a8a1e45fe8a8a1a2e8a1e62e8a0e45fe1e68a0e25a228a20e8c1efa271e20afe2e21f7f8c8c222a0e21f1f1eef2323d2428c1ebf0e21e7f1e21d6f0a221c7f1c6f221cff28c8c22d22e8cdbdb4e24a228a8a25eea0e7d7e0afe9a1fcf5e71f6f2e73e28a8a51f0f51edf51eea1eafea0e0afe9a2e71e6f71e1f0e780e71d5f0e71c5f1eea0e79b0e72e0afe3e79a775a45fe5a25eead1e0afe9a72e0afe9a1fbf5e71f5f3e71e0afe76656565a5a51eea1e9fea0e0afe9a2e71,0x902fe66001a002fe02fe60002fe6602fe667e08a00e4a04a4a9c4a0e53fe1e36fe4a71e4a9a4a4a280e4a236f0e4a22df4a0a2a4a4ad4a4a2a4a4a222f4a4a0e53fe4a4a21ef53fe5e4a213f2a1e4a1a4a4a53fe53fe1e4abbbb4a304a53fe20bf224a4a21e7f4a9c9c4a4e55feda0e7d9e9a4a880e9a4a235f234f0e9a4a22cf9a9a4a225f9a1e55fe0e9a4a21df55fe8e9a0e4a21bf9a9a4a74a212f72e55fe6e9a4a4adaeb4aebdaebda55fe55fedada20afda2e9a4a771e9a4a71e6f74a7dfe04a4e52fedad1e9a4a74e9a4a99a9a4a233f9a9a4a22bf9a9a4a224f9a1e52fe0e9a4a21cf52fe8e9a0e4a21af9a9a4a74a211f72e52fe6e9a4a4ada04a0e0da52fe52fedada209fda0e9a4a771e9a4a71e5f72d9c9cd24e4bfe12ecadd3ecadca0e4bfe10e2add227f2dd222f23e4bfe115eca4e2a96fe2e2a210f2a2e4bfe0eca8e2a1a96fe2a2a44144141414bfe4bfe11208f14141441144111e2a1e4f2a0d0d2b12b11e2b1ecad0eca00d2eca1e2a218f3e2a020ff2a2e12cf0eca1e2a010140040012cf12cf2b0207f11eca0e2a01e3f2add808dd02a2a032b1c01c2b304b4bd4eca4b01a20ff4e2a1a0301a01a03000a00a2e89fe0011ecadcaca0a00d0a0e89fe1d080a80d0a0e2a2e89fe0114b05b0a5b04b0a1e2a217f06ee2a010140040089fe89fe10206f101011a0301a0301e2addddcaea9aeadcacaea9,0x4433cfe31e40e34a7a7a42e35e541a642a2a3e63630a005e5340e31ecf4367a64a6d1e52e355d2e59a65661661a662a5e62e3264f33e63631eff0e6005e5300e367a6d1e5d2e5d51e1d11d4e13a0e3d2e3d3e33a0aee325af0e380e324df0e323ef0e39b0e3ac0e34ae307a0d5e3a1e7d2e7d706ee14e1a119e1a2a1a1a259f2e2a24cf2e2a3a2e2a1e72a2a0e1a1e2f1a2a1a67a622e8afe663ca225dcaca566d20e8afe30e2ad624bf6d6250f63e8afe334b21e54b64e2a6bfe2a2ad02ee2a1ad2a66336330e638afe8afe33d3636346334633d2e2ad60a6d0a2e6cfe663ca50a5dcaca59a66dd9a0a0e6cfe3dd868dd60e2a3e6cfe334b0a1e54b61e2ad0e2a24efce2ad4e2a663636366336cfe6cfe33d3636346334633d2e2ad08d80ddd0d0dd0e2aaea5fe003ca59a5d0eca559a0504bd0eca59a00dd9a9a0ea5fe31e2ad06ee2a030340334030030033a5fea5fe33d303031e2a4a01e4a02e4a1e00e168f00221f168f4e4a004a61e4a3e00e4a04a0e01300e3a039a4a00e700d00400400227f001a1a00e100100440039c01e9cab7dfe2e9c237f9cabab22efab0a7dfe7dfe8aabab220f7a2eab9c9cab214f7a7a1eab7dfe20cf8a8a0eab7a004a9c33a3a39aab9c0eab9c9cdab1e9c2a01e9c1a1a9c0e2a9c1a30039c9c000e9c03a0030edc009a0dc9c9c0002fe009002fe02fe00d001e9c2e088a0021ff7a0edc,0xa61e7aab039f7a7a273fab7a7a8a4e7a0c7a246f2e7a90c0c7a9c2e7a4a2e7a9a4a7a0e77a7a1a1a7a0e2a3e7a2a7a7a87a8d7a7a2a2a87a7a660e7a61e7a767669a64a7a7a662a1e61a667a6e68a008ad669669662a3e7a6002e7a97a69008a8a0e4a64a4a7a4a0eb2fe1e36fe4a71e4a9a1e4a272f4a4a1a4a4a2a0e4a26ef26cf4a344ab2fe26af2263f2e4a2257f0a4a4a245f244f4a4a250f4a4a2a4a4ad4a4a2a4a4ab2fedbdb4e4a224a7a7a4a5e9cfe0e7d9e9a0e4a276f4a4a271f9a9a4a74a74a70e4a70e7a4a26df526bf51e9cfe269f9cfe2e9a4a7262f9a9a4a77260f9a9a4a89a9a4a256f9a9a4a243f9a9a4a9cfe9a9a4a9bae9a4a0e74a039f64a5e5afed1e9a4a74e9a0e4a275f4a4a270f9e9a0e4a564a0e651e5afe268f5afe0e9a4a7261f9a9a4a7725ff9a9a4a99a9a4a255f254f0e9a4a241f240f0e9a4a5afe9a9a4a9bae9a4a0e767a64a5e3a1e7d2e7d2e72a2e1ad6e1a661610e611e3a267f3a1e70e1a41a1a6bfe0e2a80e2a24ff0e2a23ff0e2a2e3a0e2a2e70e2a1a2a1e1a0d0d5e3a1e7d2e7d2e701011e01e3a266f3a1e725cf2e2a24ef2e2a3a2e2a1e72a2a0e1ad2e1a2ace1a41a1a20df2a1a1a4a4a66160033e41e31e640e35e56640e642e63636005e5340e31f2f40e31e6552e33e59a657a7a6611e61a6113e633660e3265f0e3660e31f3f0e63636005e5300e36d5d661600343,0xfa271e20ffe1e2297f2124e8c0e2bbbb212142028c293f2263f3e20a2287f2128c8c22128c8c22281f8c20edb5e24a228a8a25eea0e7d7e0ffe9a29cf2e7296f3eea2e71e0ffe77ebdaebdaebdaebda1eea292fea0e0ffe9a7262f2e7290f0e780e728cf0e7286f0e7280fea1e79b9b1e72e0ffe3e79a7705ffe025eead1e0ffe9a72e0ffe9a29bf2e7295f3eea2e71e0ffe770da021e01eea291fea0e0ffe9a7261f2e728ff0e790e728bf0e7285f0e727ffea1e79b9b1e72e0ffe3e79a7728a8a25e3a1e7d2e7d706ee10e1a81a1a111a1a110e1a27ef3a1e1a83a6e70e1a2a2e1ad2e2ad34e2a1e72a2a32e2a1a2a1a0d0d5e11e7d2e7d706ee14e1a119e1a2a1a1ad2e2a0e1a32e2a1e72a2a32e2a1f4f1a2a1a07c0d1eead2eeadea11e3a114e3a7e14412ee13a3a113a3a113a3a113a3a113a3a113a3a2e13a3a0a1f13a3a28a8a25e11e7d2e7d72e13e1a0e11e1a114e1a110e1a11d0e1d8e14b0e15b2e12a19ee100a00a5e3a1e7d0e700d72e102ee1ad0e180e18e3a2e709ee13a1e71e1a2a0302a0301180e1d10d0d1a1a00ee11e7d1e72e14b13e7d72e11e1a114e1a1e12e1a0e14e1a11ee11e1adddd1e7d2e7d7d0cee3a434343431e75e3a1c3a4a61e4a64a4a4e64a03e4a258f64a0247f1e64a62e4a0e64a4a664a334a0e3a4a4a9a4a4a771e4a2a2a02a1a4a0334a4ad44a4a2a4a4a24bf4a0d4a4a2a2a07,0xce30b0bd0e0b80e0b0cfe0b0b6c9b1e0bccac1e0bd11e0bd11e0b0fbf32e0bd08d80ddd0d0dd0e3d554fe5d54feccd5554fe0556cd54fe54fed505d54fed161d6113a0113a2e61516030313fe04e0cfe0300dd330cfe02e51e13d3d3b0fe13feb1fedd332c1f2e51e1310fe10fe3d7a7ad1e5d2e5d51e1d6e14e3d7e30e0bd3e0bd8e30b0bd0e0b80e0b13fe0b0b9b0e0bac5e10e0bbafe32e0b67c6d1eead2eeadea11e3a114e3a8e1dce1d04ee13a3a113a3a113a3a113a3a113a3a113a3aae13a3ad7a7ad1e5d2e5d51e1d11dce1d8e13a9e0b3a1e0b2e3ad0e0b80e0bd0e0bd0e0b9b0e0bac1e10b0b4e3ad7c7cd0ecb5d1ecb5dcb1180e1d0e1d0e1d0e150e19b2e1d2e1d115be1d0eee10b2e3a0b0b3a0b1e3a67a6d1e5d2e5d514e3a113e3a4e3d7e33a3a0e0bd7e0b2e3a0b1e3ad0e3a80e3ad0e3ad0e3a6c9b1e3accac4e3a0c3f30e0b3a3a201e20221e2b0e21e0202e22e0284f2b00e84e200220e01100e3a000ffe200e7001a1a00e13e01a001001001a008a01e8a24fe5ffe8a8a298f8a8a0e24fe8a7c8a7a3e8a0c8a288f8a283f8a8a880e8a90c0c0e8a9c0e8a22e8a0ffe28a0e78a8a1a8a8a118a8a1a1008a1a8a8a88a818a8a1a1a88a8a000e8a01e8a70dc000ffe5ffe5ffe8a8a0018a8a001a1e8a00e8a5ffe5ffe3e08a0e01009009001a2e8a2e0282f8a0888a009dcdc8a8a0e00e20228a20e8c1e,0x23fe2c23fed2cd23fe2c23fed2cd23fe2c23fed2cddddddd44ddddd2c23fe23fe2c32bf325f317f310fd13fed2e9f2e3f0cfe2c3f2c23fe23fe2c2bcf2b4f2a7f2a3f408440d4d0d0dd0e3d52c5d2ccc45440556c42c4d505d2cd161d61440113a2e61512c40d440d2e40dd33337f0e4523fe4452c441264f4411e8f332af3316f313fe413fe42e8f001e51e1310fe10fe307a0d1e5d2e5d51e1d6e15e3d7e3d0e380e34339b0e3ac5e10e3bafe0fee3d88ddaa88daad5aa5daad7c88d7c17c17c17c17c7a18817add7add1e51e17a810e817a2f9f7a2ccf1e51e7c7a880e17ad7a2defdd7a2f1fdaa7a55ac7aaaaa3a7a0e17a3a7c1c7a47ade8551eaa52e86e14e3d7e383e0b2f8f6e50e12e0b1e80b0bdd1e0bdd1e0b6c9b1e0bccac1e0bd11e0bd11e0b0faf32e0b0e3d2e8d2e8cc852e86caaaa4e8d2eaad812e8d83a4e817c17c1eaa29fe2e832e833dd3dd1e51e13829fe3e8332f7f2f6f32cbf2c2f31eaa532bbf0e12a2f3883d88d5588d2e5d51188d6e14e3d7e30b0b0e8ce30b0b29fe0b0bd0e0bd0e0b9b0e0bac5e10e0b832e0bddddddd53afe5d3afed53afe5d3afed1d1dd1d1d1513afed3d313fedd332e9f2e8f2e51e13dd3dd32e2f33b0feb1fe2e51e1313fe13fe3dd8d8ddd0e33afe3afe1e53afe3afed3add11d1d13ad3e13fe0cfe0cfedd330cfeb0feb1fe07a0d1e5d2e5d51e1d6e14e3d7e31e0bd,0xd2e3ad7eea3a3a01010378f134ff010eea13a266f0e3a1e7c12fff0010eea13a2b5f4e3ad0e3a80e3a13a3a6c9b1e3accac4e3a30e3a40e3a0b0e3ad0e3a1180e1d10d0d3a3a2ecbdcbcccbcb2e16c4ecbdcb1e1d3e13a3a3b1f1ecb02ee134ef14ee11e3a67c6d1eead2eeadead6e3ad3e3ad0e3a80e3a14eea2e3a661616377f134df610eea10e3a204f1e3ad3a13ad3a43a3a1e7c12fef6610eea10e3a2a8f1e3a0b3ad3e3a088dd588daad505daad188d2e61e6a84e436cf8e47a7a8812fdf001e52e1881144d0e4d0e49b0e4ac0e43a40e10e42e8446e8551eaa52e86e186e333ff7e106ee3433dd1e3dd1e36c9b1e3ccac1e3d11e3d101ee3d2e8d2e8cc852e86caaaa4e8d2eaad812e8d83a3e82e61e6a829fe3e833036bf4401e511265f441329fe829fe1e832fcf001e51e13883d88d5588d2e5d51e1d6e1330e82e333ef7e3433d0e3d0e39b0e3ac5e112ee3d0d0ddd5b4fe5db4fed505db4fed161d2e61e6a1e436afbe432df1319f113fe001e52e13cfe3cfe4d0e480e41449b0e4ac0e4d3a1e4d11e40cfe0e40cfe0cfe44ddddd587fe5d87fed587fe5d87fed1d1dd1d1d1ecb32cf3318f32fbf2faf32cef2cdf1e51e13d3d30cfe6afe95fed53d53d13d1331c31c3307a0d1e5d2e5d51e1d6e1d0e3d0e3d336afe95fe6e55e107ee3d0e380e34336c9b1e3ccac1e3d11e3d1ce34d4ddddddd6afebafe95fed,0xf37ef535af343f1ecb5331f531cf5305f52d2f1ecb50eacd1eccac6c7ecc2e5acdaaaadd1e6c9bcc6c6c3f4f3ecfaaaa3ddf3d2f3c7f3c0f3b7f3b3f2e6c9b3a8faaaa395f38af37df36ef359f342f339f2e6c9b291f268f209f1e9f330faaaa312f304f2e5f2d1f2c5f0e6c9b2bdf2b7f2adf2a4f0e9bd88ddcb8cbdaadcbaacbdaa3a7f881389f37cf1358f341f1ecb132ff881303f12d0f1ecb18810acf5dfe59fed1d1ecb2e1d11d11daaaadcb0eaad2ecbdaaaa1e15dfe59fe1e13bff0e13b2f1ecb0e1aa5e1357f10ee12e3a11d0e1d0e19b0e1acbe1d2e1d2e16e8eaea1eaaea8ae3a66161637bf1356f610eea11e3a0e81302f6610eea13e3a113a3ad0e3ad0e3a6c9b1e3accac1e3a0acf0e3a30e3a40e3a0b0e3ad3e3ad2e1d2e8ccaaaa2e16caaaa3e8cbcb2eaa062f113e808ee1355f10ee11e3adaaaadd0eaadaadeaaaeadaa062f5dfe59fed3ad1eea3a3a6faaaa394f388f37af36df354f340f338faaeaeaaa3adddd3a32efaaaa311f301f2e4f2cff2c4faaeaeaaa3add1e3a686d1eead2eeadeadd3a3a0e83a3a3c6f0e3a3b6f5eea0e3a13a3ad0e3ad5eea2e3a661616379f1353f610eea13a3a267f3a205f2e3ad3a13ad3a43a3a7c7c881300f6610eea13a3a2b6f3a2a9f2e3a0b3ad3e3a6d6d1ecbd2ecbdcb1e1d13bef00ee1350f10ee1d0e180e13a119b0e1ac3e1d2e1dae107c0d1eead2eeadea,0xd88d3f7fcbeacb3e0feacbeacbea3abf88538df380f535ef345f1ecb5333f885307f52d6f1ecb50eac6cccccd1ecc1eea5e5acd88dcc6c6cd1e6c9b3f6f3edf883dffcafe3c8f3c1f3b8f3b4f0e6c9b3aaf88396f38cf37ff36ff35df344f33af0e6c9b292f269f20af1eaf332f88313f306f2e6f2d5f2c6f2e6c9b2bef2b8f2aef2a5f0e9bdddd3f5fcbeacb3defeacbeacbea3a9f539bf538b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 812 [0x7827b5410778237b541008884823541008a98823541008882354103c0888235408100888e8234107882318410788a82341078823584107883825410766d88235410088822854107882283541008885923541008882893541008880a235410088823541092d0888783541078878235407887823541008235419b0788235419b00888235410b6d0845d2354107882305d41078823d3d41072ea54106882ea541072ca54106882ca5410795d2354107f1d23541700823541f80723541f8700848235470748235417008a923541700823541703c082354087072354081700823519106235191707e82341707231841707db23417072330d41707a823417072358417073825417073823541700866d2354170082354170bdd0822854170722835417008b5d2354170082b7d35417008ba235417008592354170082354176a0082893541700816d235417008492354170087835417078823547078823541700848d823541008a9d823541008d82354103c08d82354081008e8d8234107d823184107a8d8234107d82358410738d825410766dd823541008d822854107d8228354100859d823541008d828935410080ad823541008d823541092d08d83541707d82354707d8235417008b3d2354107b3dd823541008d8235410793f0883d235410778d823540778d82354100888d8354107486235107a962351076235103c7623508107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1923) (nx := stop_x_7) (dH stop_P_8 1032 6359 [0x4fe7e34b0e35b0e31a0e32a3e35e5d55e1d6e101ee3d02ee306ee431a34307a00a2e50a0e500d05162e10442e0102e10102e13ffe00d7a7a01105e50d100e10019fe0e00a00a9e5d2e5d55e1dae11e33ffe03ee319fe01ee31a0e3aaf2feaaaa099fe98fef3feaaaa2ffef4feaaf5fe2ffe00f6feaaf7fe3effaaaaf8fe2e6aa2ffe2ffe60aa0398ffbfe0fdfe0fefe363f349f0e02ffe0aa1e6335faaaa315f30df30cf02daf02c8faa2ffe2ffeaa62baf2b0f60eaa089f99fe98feaaaa06c9bdaa2ffe0cc2ffed2ffe9b03a610163a030404030d0bdd2def0dddd0b08d8e8400f2eaa3e83caf7c3baf7c0eaa7c1e8390f383f7a362f348f7a0eaa7a7c7a20cf7a1e830bf7a2d9f7a0eaa1e7c7a3e8089f886c9b1e8ccac1e8d3a1e8d11e8d31e8d41e80b0e8d4e851fe3e841df8ccaaaa2e86caaaa4e83fff2eaad812e8d83a3e82e60eaa642e832e86382f6361f661eaa1e6d2e80b2e830af667c0eaa1e7c60e899fe98fe0eaadaa51fedd0eaa406f0eaa403faa3fef3efeaa3efe3fbfaaccd3efe3efeaaaa3efe3efe6cdaaaa3f8f3eefaaaa3e1f3d4f3c9f3c2f3b9f3b5f1d3ad1d3adaa3efe3efeaa3acfaaaa397f38ff38ef381f370f360f35ff347f346f33bf4ddd3ddd4d3daa3efe3efeaa293f26af20bf1ebf334faaaa314f309f308f2e7f2d8f2d7f2c7f2f1fd0bddd0bdaa3efe3efeaa2bff2b9f2aff2a6f0edb,0xefe120fedada661615cfe661fe1e4fee5fe61efe1efe11338f161616d1d61440f69196b7fe111fe5cfe64e1efe1967176911a6d1d61a11dfe61fe1dad66116612e62e161612e61e10a553e68e1d1e616162e161611a112a112a111a111a61e1d63e1dad00161100110c16e010102e1010102a1001a10e0d7a7a02e1007fe0a00e50012e0d000c0e0a160a0a11d7a7a0a2e12e0a11e0a6e1d0a1128a8a0a0a2e127711a112a2a110e1a1e12a2a3e17a7a001614e01bbf11e010102e10105e12e01105e500e10e0d00331e0502e31e50007fe057a7a0016600d01160e0331e01e30d0e030302e303030300e30d0d00a00a0e33e19fe00d19fe19fe003d50a5d0ad500d0ad0a00d0a0e19fe3d15a1d2e5a0a000a0e19fe30a510a0303ddd04402e19fe3030303031e41e341e32e5d53e45e1dae12e4de343ff2e3d400ee307a0d07a0d3319fe02e33e5d0e50007fe01e500d05165e103030e401e319fe19fe0e3337f30030303030303d0e02e303030300e30d7a0d223535003d0e2d2d500d20e53d221d210020e12e2033033eefe03d00e35fe33336f303030301e32afe0808040d3d3e35fe5334b25b05b24b01a21e11a033404033007a7a00162e02e100110eefe02e10105e12e01105e500e12e0800333e04e50007fe057a7a0016600d01166e00e335fe0e02e3002e303030300e327a7a29e5d2e5d55e1dae107ee335fe334,0x7a0a0e80e0a7a7a882e0a8aabab7a7a0a00e0a355307fe0a0a550e0ad60a0e10a0a330a0ad00a330a0a80a82afe0a0a3387a7a000e7a01e7a5050007fe00a7a7a0016600d667a67e0d3e7a02e7a07a096608a000a7a7a660e0a0ea2fe0c0c0e0a51e0a07fe0a0ad8fed7fe0a611e0ad6fe0a30a3d0a40aa2fe33bfd5fe4a0a0e80a0a0dfe0a0a40a0a30a0a80a0a30a0aa2fe0efe0efe1e0a224a4a0a0efe0ad7a7a0c9edad0fe1eda0c9e545af9e5445f0e580e53dfe7e570e5ca3e550fe55d08ee5d7a7a0a5da5da5da5da0e5d6e07fe5daccfeda7adacdfecefedacffeda0a1eda07fe07feda0a0e7a597fe0a92fe5d1fed2fed3fe50fe50fe5533af50e07fe1eda5444f7a8587ac7fe525fe97fe0a4e50fe52e07fe0a9a57da9a59ada7543fe92fe500a00a9edad9fe60a000a9e5456f9e5443f0e590e539fe7e570e5ca3e5d2e532fe07ee500a00a5e32fed2e07fe0e51e32fedafeda6dadbfe60a000a1e32fe3e07fe050591fe084fe0dcfe449f032fe32fe50339f51e07fe050505442f09590c2fe51cfe91fe04e32fe59a0755b09a5709a59a07517fe84fe0d7a7ad9edad2edadda9e1e2fe9e1441f0e190e122fe7e190e173e11efe0bee17a7a6616e64a164a62e14a165e12e631efe1efe307fe0a60e5661efe663000e34a1a01ad04a331a620fe6d2e1efe661d20fe20fedad20fedda66d20fe0e1efe1e11e60e1,0x2b2b3a2b2b44d2b2b6ad74744d422b2bba2b2b3e40baba2bba2b2a6e2b3ba552b1e40e2b0e4351f2b40e03036a03fe6a4a5ad113a6a3e16ad71e6a9a6a6a5a5a15a11a02e103e6a2e1350f11005a15a1d0e5a1e16a6a55100300308a020d003a2b2b00d2b2b8bd78b8b0005fe8b8b00d08bd5a2a5a5a001a4e2b0e8b5e034ff2b0e0d1b1b02a0040040031e035535c8b001fe01fe50e5a0d004400301b0d04c04a4001e1001a0e0d003e13a03e16ad01fe6a6a005c6a6a76a6a009a6a6a0015a2e1001a010e00e16a141e0d7e034ef10e068a626d663a2b2b66d2b2b8bd78b8b6604fe8b8b66d68bd661a662a4e6d1b1b614e2b8b8b558e634df2b60e03033e1b1e52e30e1b551e3b4553b1b1b1e140e30e42e333ff1e51303d43dd33d03e35c5301fe01fe533d133d11e34942dd1e52e355d2e59455d1d1e1332e42e333ef3303d43d0e307e51e10e31e4d00a0d0a43ffe01e48fe2e42e48fed6a0a6ad0a3e4d6a00d0a1e48fed6a5a6ad5a2e6a000a1e48fe1e6a0e4048fe44019fe40d48fede401e41e341e32e5d53e45e1dae12e44e36afe8e3d2e31a404ee307a0d07a0d552e33e5d2e5bc03e5d0515a5e13ffe0e403e395fe33d1b1b2e35c5301fe01fe533d133d13319fe337a0e0e1fee0fe00defe64e090fa08fe001e15cf0fa091e6000a0e01100e50007fe0a00e50e6112e0d007a0a0e7a0e0a7a7a0e0a0e7a447f,0x3b6adddd3b3bdd0e18e1ffe6add2e1ffe1d3b3b6ad3bcad76a3b6a76a9d3b6ad6a3b6ad3b1ffe1ffe6a16a16a163fe22fe6a63fe6a11e2fe110e1ffe11358f1ffe341f10e6a112fe65fe66fed6a11d6a11d1d1d0e1ffe11e6a1d11d116a1b6a2dd113a6a3e16ad71e6a90e6ad1b1165fe66fe1e11a6a1e11a6a11e7fe1e6fe1e14e6a2e1357f3e15a1d6a1e1441e1d001d1110fe10fe10e6a550e1d11441130e1b5a5ad1b5a1b1b5a5a1b2b2b5a5ad5a0e1b78b8b5a5a98b8b5a5a1b6e8b0e5a0e8b356f2b8b15ad5a5a1a5a5a45a5a1a5a5ad5a5a0d0e5a312fe12fe35c8b5a01fe01fe55a5a12fe5a5a30031b1b4baba3e1dbaba1e1bd1011d1d1b1b112e1bba3e101fe3b3b115c3b3b1b1b7ba1e3b0e6a3b1ffe110e1b9eba2e1355f11d5a91bd1b1b5addddd5a1b5add7ffe1dfe5a8e12fe5add3e12fed8b1b8bd3b7d78b3b5a75a9d3b8bd8b5a5ad3b1e12fe1ffe65fe66fed5a1a5ad5a1a2e5a0e12fe1e8b661b6e3fe7cfe11fe67cfe67ffe5ae4fee5fe61e12fe6354f12fe340f12fe1e8b0e65a5a91b5a5ad25a5ad5a5a3a2b2b5a5ad2b2b8bd78b8b5a5a98b8b5a5add5a1b1b5a2a5a5a1a5a5a2a5a5a1a6e2b1e8b5a15ad5a5a1a5a5a45a5a1a6e2b8b8b558e6353f2b1e65a03036ad6a4a5ad1106fe6a3e16adca1e6a9a6a6a5a5a15a402e101e6a2e1352f11005a15a11a0e5a001e16a6a55100300348a422bd,0x1b1b96adddd1b1bdd0e56e30fe6a55dd3e30fe4f5f6a8b6a4ccf8bca6a76aca6a76a6a8b6a8b1e30fe6a56a59ffe3dfe6a9ffe6a5545af550e30fe5535ef30fe345f50e6a510fe01fe01fe9d5e01fe55d1e01fe1e51e6a2e5deb0e1bebdddd1b1bdd78fe43fe72fe8e10feebdd3e10fe30fe5c5cdd5e5c2c2cd7e5c2c4f4f4e6f1b1b4cbffffe9a4bbf7eb9aeb74b8ffcfefafef1fef0fe1e10fe0e5c2ceb1bebeffe7bfe25feeb7bfeeb78fe72fed1fed2fed3fe1e10feeb35df10fe344f10fe1e5ceb2ceb26bfeb1edf44d0e4d4d0d0dd5542e71fe452e4d43e71fe4f3fba5aba4caf5aca2e472e5a1e71fe8e4458f4e435cf71fe3e4d1e01fe53e5c001bfe1e56a6ababa53e43b0e4d4d5a3b5add4bc44e4dfe2e4d43e4dfed2e5c5b45c41bfe2e5c1e4dfe4f2f6a5a6a4c9f5a9a2e44b7f2e5a1e4dfe1e5c6a6a8e4457f4e435bf4dfe7e4d6a9d96addd5ad5add0e56e1bfe6a55dd3e1bfe4f1f6a5a6aedfe5aca6a76aca6a72e5a1e1bfe6a56a56dfe39fe6a6dfe6a55456f550e1bfe5535af1bfe343f50e6a5d1e01fe5dd01fe6a0e5c0e51e6a2e5d5a0e3b5addd5a3b5add62fe17fe5a8e2cfe5add5e2cfed1e5c2cdd5c5c1bfe2e5c2c4f0f4e5f3b3becfe5a9a5a75a9a5a75a5aeafe5a5ae9fe5a0e2cfe5a2e5c5a03b0e8fe60fe1cfe060fe062fe5adcfe449f01e2cfe0359f2cfe342f2cfe5c5c02c6605ad6a0e,0x3f2b0db080040040031e0d3010fe10fe5035c2c001fe01fe50e5a110d00440032e1b01b1b7a7a2e1b546f53ef0e1b3bfe521f2e3b0a511f3b1b1bab8aab8a0e0a7a0a7a1b1b362f1b348f00dd1bdbdb1e1b35c2c1b01fe01fe51b1bd5a1b1bd11b5a30031b1b4001b0040028fe000e1b00d1b018fe000e1b0e02e1b2b2b00545f2b2b01fe05005c02c1b1b47fe0dc0090900d2b2b00d2b2b1b2e2b41e0d7e0361f2b0bb0e3bbbd18fe8bfe8cfeddd2edb3bbbbb53df2edb536f0e3b52bf3b520f27febbbb51af3bd27fe3b27fed2e3b4f9f4e7f3b3b4d0f4c3f4bcfbbbb4bafdddd1edb3b27fe27fe3bbb3bbb49bf9afe0dfebbbb3dbb3d0edb3bbb360fdb347fdbbb27febb3bbb26cfbb1eef23b3b2dd03b3b09bfe0efe00ddd3b3b2edb544f53cf6edb535f52afec51ff27fe0a27fe9519f0a510f50ff27fe3b27fe505f504f3b01fed52c55cd2c4f8f4cff4a24a24b6f4b3f4abf4a8f15a15a0a0a9afe0abb9bfe0ad6fe0303dbdb35ffdb346fddddd3d30cfe30cfe3534fda31feda529f31fe50efda31feda503f31fe0eda34f7fda4dffda4cef4c2fda4b2fda4a7f5eda4343434331c331c34343434340d440d4d0d0dd332b2b32b32e0cfe003533f6a31fe6a528f31fe51ef4da1e40518f431fe450df6a00502f31fedada6a34f6f6a5a6a4cdf5a11e404b9f2e5a116a31e6a5e403345bf0e432e0cfe4303030303d6a,0x33367f1e531e2a07a0d9e5d2e5d55e1dae11e3d8e3371f8e3d0e3d0e3483f7e3d51e3ca51e31a12e301b021b1b2b21e2bb6fe0e2b9fe2a7fe6a00b5fe26a26a2bcfe0e2a6fe2ba002ba2ba2e205ee416fe441afe40d0b0e401c1c0e404b4b0e405b5b0e401a4402a2e4041b01e1b56df1b01b1b7a7a2e1b541f40e1b524f43e3b515f3b1b5a4d6f1b5a4bdf448a3e445df41b1b366f1b40016fe41bdbdb1b383fe02e1b35c2c1b01fe01fe51b1bd5a1b1bd11b5a3003442565f21b55ef1b2321b1b28feddb2de16fe53af0e252ff25bd5b24b25b24bd4b2514ffa2fa508f2fa2fa24fdf24e0f224d5f4d4f4c4f22a21a22a21a4a4a24a24a24a2e2421b442421b1b44324489f444cf0e16fe434af16fe2fa4224a420e41b2e40e1b56cf56bf5a5a55af4489f1d5a1b5adb55afdb0e16fe44540f42e16fe539f52ef523f4fa4451cf4201fed52c55cd2c513f507f4fcf5a4d3f4d2f5a4a44215a15a7e445cf0e4365f16fe403bd3b3b0dd2e18fe3b0053ff18fe538f3b3b34fe52df3b522f34fe0051bf2e3b4fbf4e8f3b3b4d1f2e5a18fe3b3b5a3b34fe34fe5a03b049cf85fe08fe00e18fe3b0fefe18fe349f18fe034fe03b6605adb8bfe8cfe883fe8003b030d0e18fe3b0d3b0d34fe1e5a03d00d03008800d203b008bfe8cfe0e080800547f3e2b537f52cffc034fe00903b512f034fe00506f03bcbfe6e5a0085fe4e036,0x51d15a1d2e5a2e1515ad0d0110d1d0e3ffe510a0a550d5a0d105abf05a9f04400e105a2f5059df5058cf1057af10452fdd05e5d55e1d6e117ee435aef07ee344df43307a0d2e5d0e500d05161e10303401e33ffe3ffe0e336af3003030303d7a7a02e35e50d100e11e05adf6b6b002e300fe5309fe09fe533591f13357ff11e3448f01e3d27ad7a24287a1afe7adb2533533553355335353d57a5d25bd554b7a554bd4b2d525d20e53d17a1d22ad111a7a111ad1a212120e12e27a37a7a3347a3347a33dd348af485f346fe46fe33369f1e51e132e07a7a0efe5e7a2e5bc7a55d7a7a2e158df7a13e3d2e3376f0e30e7a0e387a348af485f2e35a1f53359cf53358bf133579f11e30e07a7a0efe07a8e5bc7a57a7a53c2e1d7a17a7a3e3d2e3375f3346fe0e7a3e31b2e3953359bf53358af133578f11e327a029e5d2e5d55e1dae107ee346fe3328fe33d2e31c2e34b4b1e35b5b1e31a1a1e32a2a4e307a0d6e51ebc2e517fe55e1dae11e3d8e3374f8e3d0e390e35c7e35b533589f11e3577f14e307a0d9e5d2e517fe55e1dae11e3d8e3373f8e3d0e3d0e301fe7e34b533711e3ca14e3dddd5e3a1e7d2e7d2e7d00ee1ad3d3d3484f31e3a368f3a1e71e1a07a0d9e5d2e5d55e1dae11e3d8e3372f8e3d0e3d0e3484f7e3d51e3771e32a12e3dddd53535353ca59a5dcaca59a5d9a0e531e2adae2ad3d3d3483f318ef18ef,0x84fe01e17fe037df17fe36ef17fe1ebc0505a5b3f5acf1e3cacfe02cfe62fe04e17fe050bfbcdbc595f758ef5a9a0583f9a57cf5a7032fe84fe0d7a7ad9edad2edadda5e15cbf8e137cf4e11dfe05ee15b2f0e190e11ffe7e1991e1ca74e12a2e1d2e17a7a5a5ada1e5a2eda37bfdada2995a5a1eda5a9da5a77da5a5a1a5a5a2a2a3eda2e5a31dfe1dfe3bcda5a0e55a5a1dfe5a5a300335a5a1a5a1ad5a5a331a5a7a5ad2e1dfe5a5a1dda7adad3cdda5a5ad3c0eda1e11e5a0e1dfe13cdada5a0e7a15caf5c0f67ffe5a61fe10e1dfe1137af1dfe36df1eda10e615b1f7a9197aa9fe112fe7ffe5a4e1dfe1995a3fda717759efda911a1a58df5ad1ddd5a1a11efe61fe1dad5a5a115a5a12e5a2e15a15a12e5a2eda551e5a2e1379f7e12995a5a2e19910e7111a112a112a111a111a5a1e1d5a3e1dad0015a11000eda13e0378f10e0d7a7a02e13bcda00e5001030e0d00328a8a00113a3a005fe200e7001a1a00e2a1e01a003032a001a1a3dad5a5a10e5a11d7a7a5a4eda551e5a2e1377f5e128a8a5a5a2e104fe210e7111a112a2a0e14b4f5a0e17a7a001631e02e336cf0e32e00e35e500e10e0299002e395321fe21fe533593f133581f11e345ef00e31e0552e33e5bc057a7a002e1d017a7a0e033002e336bf1e513460f0e7a99002e395374fe74fe533592f133580f11e300a00a51515001d50a5d0ad500d0a0e,0xa4d41e1406fe06fe12e6a41a14d16e43c0e05f4f5f1f005e6f5a3e0fdfe2b00efe0e0330552b03bc3c00e52e5a030e0d0035baffa00e80018fe0e2b880990fcfcfa0059af5a00588f5a1e04003038003037a5a1e7a5ecf3c7a7a0a2e7a383f3e7a1b7a3e3c7a3bfe3bfe3c7a7a599f8a7a7a587fab3e7a0efe2e7abc3c7a0e57a7ad5a7a0e13e7a54cf1e7a000e7a01e7a53c3c00bc3c3c7a7a0015a5a00d5a5a7a5ad1e035e0382f7a01afe009009003005b9f7a00e90e07a7a88099047fe47fedc00598f5a00586f5a2e03c3c0e03c3c1e0efe5f3f5f0f5ebf5e9f5d53c5bcd3c5e5f5e0f15a15a0a5bff9bfe0a03030efe0efe381f0efe370f2992dbdb9bfe562fdd1e0efe90a5a4fececfa5a0f0a597f2590f4a585f4a57ef20a0ad7a7ad9eda5dff2eda5e55cff8e5380f4e543fe55d00ee55b8f0e590e530fe7e5771e5caca4e55b2e592e5d7a7ad5da5da5da5da0e5d6ebc5da5e4fda7ada5def5d7fda5d5fda5d2f1eda1ebc0e7a55cef5c1f5bef78fe72fe92fe50e43fe5537ff43fe36ff52ebc1eda55b7f7a8587aaefe510fe78fe72fe4e43fe52ebc5dbcdbc9a5596f758ffda9a5584f9a57dfda7550fe92fe55ad5ad9eda5ddf2e5a5e55cdf8e537ef4e5d2e517febe55b4f0e590e51bfe7e5771e5caca4e5500f0e503c0d5e17fed2ebc53ebc5e3fda3c3c5dcf2e5a0e17fe5a2ebc5a03c055ccf5bdf062fe0,0xd00a0d0a5e2dfed6a0a6ad0ad6a00d0a1e2dfed161d61000a1e2dfe1e6a1e45c4f03ee4d440d440140d2dfe41e2dfe06fe0e409a440ca4401ab8fe1e406d6ad6616161010a1e11e6a16161010a1e11e6a0e1ae44]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 800 [0x5410723e2d54107480a235410080a2354081008e80a2341070a23184107a80a2341070a23584107380a254107380a235410080a228541070a2283541008ba0a23541008590a235410080a235416a0080a289354100824d23541070a24d235410082354132d070a2354132d0086c2351060a6c2351070a2ce235410080a23893f54100816da823410716d592354100816d289354100816d0a2354172354e0d062354e0d1072354b2d0623541b2d072ddd5410627dd54106fcd235410723543dd107235f1e106a82341092d719e25410628bd54106ba23541092d085923541092d08235416a092d082893541092d08484923541008492354081008e8492341074923184107a849234107492358410738492541074922854107492283541008594923541008492893541008492354192d70a492354170a4923541008fb2354107fb492354100823541c0d074923541c0d0084878235407487823541008a97823541008782354103c087823540807782354081008e8782341077823184107a8782341077823584107387825410738782354100866d782354100878235410bdd087822854107782283541008ba782354100859782354100878235416a00878289354100816d78235410087849235410082793541077827935410087823541041d08a4d23541070923510678092351079a254106789a254107789a2354100827b54106,0x2895416a07da2354107d5d23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1923) (nx := stop_x_7) (dH stop_P_8 1548 6070 [0x34f14fe14fe6b4387f14fe2fa4224a42426b6b4432ebfe0add0ad0add0adddd0e0a08fe6d6b11d1e14fe0a550a6605f1d1619f6d445c9f9e46b0e4434f462bf14fe414fe14fe6b444afafa4618f244603f4a446b6b2e408fe7b67b7bd7b0a7b7bd7b0a1e7b09fe1e7b00fe1e7bd7b7bd7bd7b17b7bd7b67b7b3e45c8f2e414fe7b47b3e47a462af7b45e7b4617f8a44602f5fef1e400a020e05af20a000ad0e2d2d6a00d26a26a2d0e2d2ba002ba2ba2e205ee414fe442afe40d0b0e401c1c0e404b4405b4401a1a0e402a2a3e40dddddfb15fefbd15fedfb15fefbd15fed1d1dd1d1d1eda434313fe5c7f348df434fbfb1e13d0bd0b13fe0b3cfe1efb1e10b1c0e31c0bd00a0d0ad6a15fe6ad15fed6a15fe6ad15fed161d61010a6a6a115fe1e45c6fbe4d1d10a13cfe115fe6a6a2e13e4d0e4d0e414415fe0e4fb0e4616f613f1e4601f11e448df0e43cfe3cfe44dddd5e3a1e7d2e7d2e74d4d45bbf4433f1e3a386f3a1e7d04ee1ad00a0d0a5e69fed6a38fe6ad38fed6a38fe6ad38fe0e69fe38fe1e45c5fde4dba6bad6ba0ba0a1e69fe6a6aba38fe1e4d0e4d0e4433f44d69fe1e43a3a1e438fe0e473e42ab8fe446d6ad666a66a2e66a66a60e6a667e6a66a66a00e156a11e6a3e428a8a414d140e3a442771e4b8fe13e4114dddd4e2dfe11ecad2ecad9a0e2dfe11e2adae2a414141412dfe2dfe11385f141411e2a,0x7bd8b66d7b1e11fe22fe7efe5bfe1e60e11fe1e8b666b666cf5caf5c0f67cfe65cfe60e11fe6388f11fe1e8b6d6d66663f657f1e6bbdfe61efe5cfe663bf11fe62ef5e11fe698b7678b961a1a619f6d6ddd61a612fe7cfe66d8bd66dd66b6b1e61e044f1e8b612e615560a55ae60d6640e62990e663af160e3a6697761a662a662a661a661a66460d661a5a05a5a60a6a0e0aba60ba0e0a2eba004a03fe03feba1e1ba0e3a2e6aba1ababa2a2a3e6ba60a0aba3556a6a55ba00dbaba440eba1a01a2aba2a1aba1a2a02a0d8bd00d08bd601e044f60c0c5e028a8a0e0639f100e3a0027701a1a02a2a11e0d6b6b00e155000fe0a009fe09fe500a0a1e0110e06b0d0d001e16ad09fe6a6a0000fe6a6a006a66a6a0e00e16a6a9e04a4c4c0463f001e100e3a0e6a7701a1a00e2a1e060c0c0e0ad0a0ad60e0a1d6b6b0a0e1551e0a6e6000ad0a140a00a28a8a0e0a638f10a0e3a3e0a1a5a0a0e2a0a1a1a0a0a2a0a0a2a0a0a1a0a0a5a0a1e6b57b6b6b41e3441e346b8842e35e54623f140e12e4380fe0a33d03e300fe5309fe09fe533d133d11e3497f43dd5d5d1d334330e4160f32e40a0e307e51e10e328841e345e54622f140e11e44a2f342d6b6bd25e14fed209ef22dd09ef2dfa2fad2fa6b6b2d0e2d4a4a24a24a6b6b2e244244fed826b6b3214fe14fe1e6b324b25b25b24b21a22a2ad22a21a1ad2426b44245bcf44,0xa608f5fff7eb10fe7bfeebd00a0d0a5e39fe6a8f6a66a68ef66a000a1e39fe05055cdf506dfe05039fe39fe5038bf51e6a666f65af90964ffbefe055063fffb631f3e39fe5fb07761cf6aca0caca607f6a701bfe6dfe0d1e09fe6a1cfebe09fe6a6a4b05b6a4b6a5b0d00a0d0a6e1cfe0ad1e00fe0a39fe00fe0a0e1cfe0ad4fe69cf7b7b68df6667df00677f60e1cfe62e00fe607b066df5ccf5bdf060fe091fe00e1cfe038af1cfe1e00fe00a1e6665f659f1e7ba8fe032fe91fe063ef1cfe630f5e1cfe09a0a705b0a9a0624f761bf69a060df9a606f6702cfe60fe0dd6b6bdd4e22fe1d6a6b6ad7bd6a7b6ad7b22fe22fe6a1ba1ba15cbf1163feba1122fe22fe11389f1ba1ba1664f658f1e6baffeba0e163df162ff4e22fe1196a7ba76a9ba1ffe63feba11fe7efe5bfed1d1d0e22fe11e6a2e1dba2a605f11dddba11dd6ad6ad6b117efe5bfe1167cf1676f1e11e6a1baba4e1288ba2e13a3a12e6aba1ababa3e11a1eba610a001d113cfe3cfe10e6a554e1400e12adba12a02a1e6b666b6e64a880e663cf160e3a664a774a1a662a2a2e616d660d0e6311fe11fe600fe0a609fe09fe56611fe3e6404a1a61ad64a1a01a6b6bdba0babadba0a6b6b1e109fe7b7bbaba00fe7b7b6b6b6a7b22febaba0e6b3e12ebadbaba2ababa2ababa4baba299ba1e1ba0e3ababa977ba1ababa2a2a2ebad66b6dd5e11fed8b6b8bd,0xa40a0a80a844fe0a0a8086b6b08fe000e6b01e6b09fe050000fe00a6b6b00d6600d666b67e0482f006b990e0643f7a00e8009dcdc0627f600610f61e008fe82fe86fe3e0dfe81fe0a6baf0c6b6b6b6f0ad0e0ad0a0dfe81fe81fe0a6acf69ef6b6b692f686f0add0a1e0dfe0a0c0c0abb6bbb66ffbbd3ddbb30a0dfe0dfe81febb38ff0dfebb0cbb0abb26efbb1f1f65ff65ef8bb8651f6bbb30a8bb8880fe0abb634f0e0dfe81fe1e0abb61ff615fbb60af600fbbdb9afebbdd0a6b6b660e0a4e0dfe0c0c0adffe1e0a6b0f0a0a09fe1e0a00fe0a0a6abf691f0a67ff679f0a0a610a0a5bff9afe0abb0a0ad0a340a40a0dfe38ef66af4a0a0e81e0a30a0a40a0a80a0a40a0a642f0dfe0a0edb3e0a626f20a0a60ff4a0a0adb0add6b6bd0c5e3dfe6aaf6a6b6a690f8b6a8b6a0c1e3dfe6a56a55cff559ffe6a553dfe3dfe5538df50e6a5669f65df1e6badfe6a0e5641ffb633f3e3dfe5fb6a7761ef6aca6acaca609f6a76a30fe9ffe6a25fe09fe09fed1e09fe1e51e6a2e596a5596a55dd6b6bd0a4e25fe0a3dfe00fe00fed7e00fe0a6a9f69df6b6b68ff685f0a67ef678f0a1e25fe0e00fe0aeb6beb66ef5cef5c1f5bef7bfeeb97fe0a0e25feeb38cf25fe00fe00feeb0aeb26dfeb1f0f668f667f65cf65bf6beb86b650f6baafeeb50fe97fe0a640f25fe632f5e25feeb2e00fe0a9aeb625f761df614f9aeb60ef9,0x51e32e4ae1403ee3d404ee35e5d5de113ee304ee431a34308824e588d85590e188d81883e46e4f005e52e180e7a47a41845e540e14844dd6b6bd0a53530a353d50a5d0ad0e0ad0a0e53d16b1dd0ad10a0e130a510a6e4f6b6b30a33496f3344fe44fe33393f1e51e1314fe662f1e6b40a2e31e5334b0a5b0a5b0a4b0a1a1add10a2a1d11a0a3340a4496f33225d5d1d36b6b2e3d1e3c8fe7e51e10e328847e5d1d2e11e328fe3c8fe400e3b016fe573fd03b0dd0e3ae28fe003d0e3bd3b5bd553b0504bd3b3bd500d3b0e28fe3d15a1d5a15a1a0101a2e5a2e15a15a03034033403003003328fe28fe33392f30303030321b1b0e24e5d2e59d55d1d1e131b1b6e30344fec8fe3dae51e10e31e7b6bcf7b7b41fe6b8f2e7b6aef69ff7b7b693f608fe7b7b67b41fe41fe607b0670f08fe08fe7b0fbfe08fe041fe07b1e6ebfe1e7b0635f0e08fe7b07b41fe41fe0620f6060bf6018fe85fe00dfe82fe86fed0e08fe7b0d7b0d41fe1e6030e030dd07b0082fe86fe01e08fe6bbf6b7f6b4f041fe00f9fe07b6adf2e60085fe2e0fa990e0645f08fe00e8009fafa0629f600612f61e00a0e0d103cfe3cfe50000fe0a009fe09fe50e6112e047ef006b00e6b0e0a6b6b0a7a0a0a6b390f66bf6b0a0e81e0a644f7a0a0e83e0a628f8a0a0a611fab0a0a1b0a000dfe0a0a3550a00fe0a0a09fe09fe0e0ad60a0ad10a0ad30a4400a0,0x54e620e60e0303991e270bf0efa3e20670f49cf8398f006f5f6f4f206e1f0220e86e290e2923320e523922554e23322d42332242014fe2233020e8222e81efa2521e92288707f4e20e866ff49bf2323d2428397f226f3f0a226e0f6dff2242232216fe223220e86e2881e95e52e94a4a24a22e51e9de59556f2f0e56def8e570e5ca0e54e90aee5dae80e5d3e97e8706f86fff4a4a24a28552e294fe3e866ef5effe58855396f52e9224a4a5894fe86f1f6e7faefe56ddf6d6fc7fe54e859a2755b29a5729a59a275885fa99fa6edafa99705f1edafa3e50e9de533fe556f0f0e56daf8e570e5ca3e5dd4e5905ee59eaa3e958e94a4a24a2aa5523e993fe3e966df5e8fe5aaaa55395f50e9224a4a5993fe96eff6e6facfe56d9f6d4fc2fe54eaa54e95729a59a27599500ee8dada2e92e11e8de18116eef0e16d8f8e190e170e11e80dee11e8dbe8d998d1e920e81e1d2d20e82e290fe3e866cf1e3fe18811394f10e922d1dd1890fe86edf6e5fa9fe16d7f6d3fb7fe14e814e911a22a196fe21a18819299d0efa90e190e12121e11e911d2d21e13e91998e1d211916ecf5a5a2e197711a112a112a111a111a1a1e12a2a3e10efa0e210e213e21e10e26ebf001e12e21a2a0e21a0e12e2123553922552e234433221a21ad22331a0efa2e212e22e17e25e12210a5a5a1e11e211a112a2a111a1a21e1d23e12e46e32e4551e9,0x90e83673f383fe388333a1f1e51e130dee80ddde85bd7e9dd7e97e815a1a0101a5a15ad010d5a0e831e9030340334033673f03383fe03388333a0f30303030300ee8771e972e800ee1a0e83672f349ef31e3a39ff3a1e71e1a00ee8caca2e96e8ce2a0e83671f349df3883339ef1e531e2abe83e9719fbe92e5a0e85a5e94004000e8039df81e96605a00ee8302e905b9d94b01a5a2a02a5a1a0300e403010ee83e9718f2e95bd02ee92e62a61a62a61a60e865e9466466463646360e8639cf81e91e68e833e9717fce91713f170ff0e131e94343434331c331c3434343430e5d1e96ad2e933fe95996a55d8eaaca9ca1e96a7973e92e61eaa933fe3e9556a56a5aaaa5539bf50e6a5d974fe1e96a5b957e90e51e6a2e500ee8caca2e90e8141414141881139af141411a04ee2a00ee8771e972e800ee1a1e845d0f445ff1e3a399f3a1e71e1a111e63a63e176a6a669a6a6a03fe03fe662e11a6115e64e1d61e144110e69918a1e139550e1d11441138a8a1e03a8a8a00d8a8a78b8b0005fe8b8b8a8a002a8a8a001a1e8a01e8a0e8b000e8a2e0d004004001a2e8a001e8a399074fe74fe50e8a0d00440030e100901100d001e4c3e03a07e176a6a009a6a6a4c4c74fe6a6a0096a6a000e1001a0116110e00e16a10e0116e08a8a1e63a8a8a66d8a8a7676604fe628a8a662a1e61a0e8a2e6d669669661a0e8a990e6355395,0xa7ad3c5bd56fe56fe3c5a56fe5a4bd3c3cd56fe5a5ad3c0e1afe7add7a7ad5a2ad2a5a1a5a2a5a1ad1a2e5a0e1afe5a3c56fe56fe5a1e7a4035a45a30405a4001afe1afe7a03a4f7a07a07a6605a3e7a003e7a21fe0500909007a6d6600d66ae7a02afe0e01e400737f7a01afe1afe1e7a07a1e60e0d88ddfb8fbdaadfbaafbdaad181dd1d1d1fb1aa29fe88343434fbfb1e1329fe880bd0bd1efb1e10b1c0e31c0b0882daa88daad6aaa6adaad188d210126a6a1aa800ee422881d001aa6a6a2e12e41144d0e4d0e4aa0e4fb0e4736f40e10e42e844226220e624e42211e621552e22e411665a5a4d140e3a0e2771e412e41142262e212120e15e21e1447e11e6411406fe06fe12e241a1415e41e95e52e92eda1e5903ee5d954e9be595572df72cf1e571ff71ef9e5771e5caca4e55b2e5d2e58a8ada49fe8a8a13e8a18a3e12e8a2e13998a0e51e8a1e1d10e8a172af729f1171df03e105fe210e7111a112a2a2e11a1a0e13d8a11a1a38a8ada9dfe1e8a12e8a3e19551e8a7e18a8a1728f0a1171cf5a3e104fe210e7111a112a2a111a1a8a1e1d8a3e12e51e95de115ee409ee36f9f43301ee8d2e97e81d1d0e131e90e8380fe34a1f388333a3f1e51e131cee8dd6e90a5bd5e94b0a7e811dd11d0a111ad111a0a2e1510a0e8380fe0a334a1f4a0f3340a3344a0f3388333a2f1e51e136e8535d4e8d2e97e81d1d0e131e,0xba1175feba11996a99baba70fe9baba2ba21e82e96eba9ba75efba752fba18ba0e8baba0e9ba1ababa2ababa2ababa1ababa0e9bad00bad8ba885baba9550ebadbaba440eba1a01a2aba2a1aba1a2a02a01ee8d1e922e870fe80e620e82e22e890fe81e61e83a6f80e922d6d62890fe875df6a6fe2751f6bdfe2745f873af6e84e921a22a26bfe21a22e862d22881e620e82e28660020e82e20e85e620d6642028665a5a2744f820e83e21a222a222a221a221a222a202a221a1a0884a4a6a0e4a01e1baba4e10a5a5aba0e13a3a10e6a77ba12a2a02a1a1eba299222e19554e1400e12adba12a02a2200e202001acf1e23e0222e0743f100e3a2e201a1a02a2a20e01e20e0355092021fe21fe1e22e04001a01ad001a01a1e4a001e14a4a21fe6a6a0096a6a00e4a6a6a0e00e16a11007e10d002a002a0043e01100e3a0e6a7701a1a00e2a1e02261e2002e20e1555e22e6002140e20a5a5a2742f123a3a8a4e22a0e21a221a22422d221a228a2d00a0d0a1e7a0a000ad0c0a0cd0ad0a00d0c0c0a0c0add7a7ad60a000a0e2afe60a0c0c0a1e7a4004002afe2afe7a03a5f7a00c00a1e635fe080a8030a440301c0a1c030a4b05b0a5b04b0a1a02a0a2a01a0a300e40301e7a00be7a02e7a07a07a6603e7a440e0400738f7a02afe2afe7a000a0c0c1e60e01afe0035a0e3c5a46fe7ad5a7a5add445aae1afe5a5a7ad56fe7,0x1a22a8a8288a2a2d3d3e3a8a324b25b25b24b21a22a1ad2e1a238a4248a3267a6d5e31e7d2e7d72e14e1a117e1a1e3674f7e33aff4e31a1e30e1ad0e380e32a0e348e34b0e35b0e34e1a33e1a0d0d5e3a1e7d2e7d2e74480e4d0e430e42a45e3ad3a43a5e7d07ee1a6e4461f42e3a3aef3a43a1e76e1a201e201e24e020765f0e075cf0e074cf800e86e200220e0d308850092021fe21fe1e2110d00440e040030035fe0040020e8224e81efa221fe21e95e28822bbbb2d23424283acf22764f0a2275bf75af2232242246fe2242274bf820e87e2be83e96a26a285522e9556a56a588553abf50e6a1e5763f7ab6fe2759f7aadfe274af873ff5e8272ca2ca2724e91e21fe04ee955be8998d3e97e84a4a24a20e82e22e894fe8eb7aeb7a1e83aaf82e9224a4a2894fe8762f7ab9fe2758f7aaafe2749f873ef6e89a2725b29a2729a29a2720e8090fa5e33fe777f6a96a76effa6a00fa1e33fe95990551e033fe33fe503a9f56a6a01e5761f0a7fe0755f0befe0748ffb73df3e33fe5fb076aca0ca6a70990d1e21fe6a902ee21fe6a5b09eaa3e933fe8e94a4a0020eaa27e9093fe91e00eaa03a8faa1e904a02993fe9760f0b5fe0754f0a8fe0747faa73cf5eaa04e90729a09a2709908e813e9dae9ba11ba1ba188113a7f1ba1ba1e175ff7abcfeba753f7aaffeba746f173bf4e8119e970fe9d1d1d0e8110e91d11d111a,0xe2a1d2a00a00abe3a11e7d72e2a2e7d1e7178bf2e1ad2a1a1a1e16e71a1a0101d0e2a2e013a3a113b1f10e711a11e1a2d8a8ad25e3a0e722dd3e7d23a8a8a288fe7e1a2d1a1e8a3e28a8a2675f5d1f4a3f462f3a3a8a8a3b0f3a0e720e1a20ef1e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 774 [0x23184081076823410648a8234107a9a8234107a8234103c7a8234081072398410648235841072358408107c823410648382541073825408107e83824106382184106a838241063825841063823b541073825412a07382395106385b2541073828c541074838235410083823540810083823184107382358410723b354107235412a07239351065b235410728c35410723544bd107235412bd070ee23541072fde3541074ed23541072354a7d107d52f23541076a2f235410748228541072285408107e82284106228184106a82284106228584106eb228541072285417a074b22854107228f954107482283541008228354081008228318410722835841073822854163822854107eb2354107235417a074b235410723f95410748ba23541008a9ba23541008ba2354103c08ba2354081008ba23184107ba23584107ba228541072326d5410731d2354107293d354107594823541008a95923541008592354103c0859235408100859231841075923584107593825410759ba25410723541dc0797d23541072b0d3541072354140d0748235416a008a9235416a008235416a03c0823540816a0082318416a072358416a072285416a07c5d235410787d2354107482893541008a92893541008289354103c08289354081008289318410728935841073828954107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1923) (nx := stop_x_7) (dH stop_P_8 1942 5872 [0x3a11e7d5e7192a3e7d1e711e2a1a1ad2e1a16e71a661617a5f1e2a17a0f665a5a13a3a113b6f10e711a11e1a0d0d5e11ecad2ecadca1e11e2ad2e2a791f3e10eca7e14404ee144110e430e41a0e4d0b1e41c1c1e44b0e45b0e42a49e2a07a0d9e5d2e5d51e31e2adae2a4e34a9f9e33e2ad0e380e340e31a8e34b0e35b0e38e2a261e26221e61e21e2b881e29e6220e6d160e3a6104fe260e70e62a6611a66d2e618a60e8a0e0a8a8a0e0a8a790f8a0a0e81e0a7a881e0a1e8a7c8a214f0a7a783f0a60e0a13a3a104fe0a0a770e0a1a60a2a2a10a1a1a0a0a1182a0a0a86816618a8a660e8a61e8a78adc8a8a04fe8a28a8a662a1e8a1a2e8a008ad2e8a662e8a9dcdcae608a0e2620a0a20e8c220a0a271e204fe1e20e0a0e8c222a0e278ff228820e0a2128c8c222a24e8c3e20a0a4a8f21628c3b5f2213f2787f782f228a8a25eea0e7d7e04fe2ddfe6e7794f7e778ef78df1e7881e79a4eea0e72e04fe2e7228a8a20a5d2ff0fe0a1eea3b4fea0e04fe20e7212f1e7786f7781f0e729dfe625eead1e04fe272e04fe2798f6e7793f3e71e04fe7778cf70e9dfe0e79a4eea0e72e04fe2e7229dfe62677f66e9fe660eea63b3fea04fe04fe620e7211f1e7785f7780f0e728a8a24e3a11e7d2e7d1e7188fe0e1a80e1a2a4e3a5e71a1a228a8a1676f1e6fe13a3a113b2f10e711a1a11a77df1e1a2e2ad9e2a1a2e2ad2a2a,0x33f2e45d3f1e40e3aae45e1a0e2a7b6ffa4c7b4f4cfa1afa4c4c1addbfa00eec1fe1ca0efa7b2f5ecafa4bd0ecafa2fa7aff212fa14e2a7afe5e2a1a7afe3e2a795f2a2ec1fe0eca2a2a0efa14c4c114fa114d1167af14acf1c1fec1fe113bbf12fafa11e2a1f9f2a094a00d0e4a6e2b4a4afc4a4a0094a4a02e4a0e04a4a5a4a4a7e04a01a002a002a001a1e01100e3a009a4a00e7001a1a00e2a3e02e4c04c4c8a8a1e37fe4c4c3bfeab1e37fe0eab37fe4c4c1eab0aab37fe37feabab7a9fabab7a37fe3bafab1f8f00dab4c4a4c13a3a19aab4c2eab1a1a4c1eab1a10014c4c02fe001a002fe02fe001a0e09900d4c0e00e4c0e03a0018007a0edc009a0dc4c4c47fedcdc00909000e02fe001a002fe02fe5a02fe02fe0e002fe02fe5a5a02fe9e04e4a0224a4ad4a4aab4a4eabfe0e4aec1e4a90e36fe4a71e4a9a5e4a0a4a11e4a1a4a4aabfeabfe4a4a7a8f4a4a7a3f679f4abf4a104aabfe3b9f4a1f7f9a4a4c9a9a4ad4a4a4c4c4a0e7cec3feda0e7d3e9a4a4b9a9a4ad9e9a0e4a7acf2e9a4a77794f772ec3fe2e9a0e4a4c4c4a7a7f1e9a4a7a2f9a678fdaf1fedac3fec3fedada3b8fda3e9a4a4a1f6f79a037fe9a9a0d4a037fe04a0e7aec4fe00dad1e9a4a2e74e9a0e4a7abf2e9a4a77793f772ec4fe2e9a4a70da04a7a6f1e9a07a1f2e0c4fec4feda03b7fda3e9a4a01f5f72a192a2a1d2a5a4c5a4a01ee,0xe8a8a002a8a8a001a1e8a02e8a49fe49fe5e02a00900dc001a007cbf8a0998a0e01e8a099047fe47fedc0e8a2e00e20228a20e8c1efa271e205fe1e20a0e22a24e8c0e267ff4b3f21028c3c2f272f1e24a4a27b5f28c8cdbdb2922ecec2e27c5f27c0f228a8a25eea0e7d8e05fe7d5f2e77d0f4eea2e71e05fe0e28a8a267ef5d5ffafecffe1eea3c1fea1e05fe7271f1e77caf0e780e79a0eea0e79b0e705fe05fe1e7d05fe4e77c4f0e77bff0e7249fe025eead1e05fe24eea7d4f2e77cff4eea2e71e05fe0e249fe0267df00eafe001eea3c0fea05fe05fe027270f1e77c8f0e790e7ca0eea0e79b0e7caca2e77c3f0e77bef0e728a8a24e3a11e7d2e7d1e7228a8a167cf1e7fe13a3a113bff10e710e1ad2e2ad3a4e2a1e72a2ad2e2a76fe0e1a90e1a2a4e3a0e1a971a1eca71e1a10e1a7bdf0e1a2a1a1a00a00a5e3a1e7d2e7d2e701011e01e3a3bef3a1e7d2e2a1e3a2e2a1e72a2ad2e2a7c6f2e1a2ace1a7bcf1a1a792f2a2e1ad28ad8a22a288a2a8adb2de3a1e7d6e74bd3e7d2e776fe5e1a2ad6e1ad3e3a6e70e28a8a24238a48a3267bf5d4f4aef464f1e3a3bdf3a1e71a26ff1e1a07a0d5e3a1e7d2e7d72e100ee1a0e3711f2e34adf333a3a3e33a1e73e1ad0e380e340e32a0e35e3a5e78e1a0d0d5e3a1e7d2e7d71e3ad2e1ad3e3a6e71a1a4480e4d0e42a0e4341e3a1e4d3a1e45b0e44b40e1a42e1a0e47,0xe4f0a7def0a4a03fe03fe0a4e67fe0a79a9adce9a7edf9a7d0f7e9a2e4a03fe03feda0adafcfe0a1e67fe3c8f67fe0e9a0a296f2e9a7e7f9a9a0a89a9a0a79a0a67fe9a9a0a9bbe9a7e3f9a9a0a7ddf9a9a0a5a0a5a0a4e9efe0ad1e9a0a77e9a7ecf9a7cffbe9a0e4ada64a0a5a5a0a1e9efe3c7f9efe0e9a0a295f2e9a7e6f9a9a0a99a9a0a79a0a9efe9a9a0a9bbe9a7e2f9a9a0a7dcf9a9a0a5a03fe5a4a5e3a1e7d2e7d2e72a2e1ad6e1a6616165a5a11e3a3c6f3a1e70e1ad1a1a6ffe0e2a80e2a5e3a0e2a2e70e2a1a2a2a7e1f0e2a7dbf0e2a6d03fe6d22e73fe661ca0e2dcacafa66d20e73fe10e2a1a686861a63e73fe114b25b65b24b64e2a6ffe2a2a7cef02ee2a1ad2a661610e6173fe73fe113c5f1616146114611294f2e2a5a7a5ad9e5d2e5d51e31e2ad2a2a7cdf9e2a0e3714f33680f7e33c4f5e34e2ad0e380e31a0e348e34b0e35b0e32a39e2a0d0d5e1ca6a9a6adcaca6a00d9a1e11e2adae2a4114411441144110e41c11e4d10e41144ae12e41e13e43c3f13e46e2a201e20223e2b0e22e0220e0d2b03a3a2b0005fe20772001a1a00e2a3e07ccf209922e2b880920fcfc1e22e02a001a01a2a001a01a8a01e8a24fe49fe8a8a0c2e8a0c0c8a7c273f2e8aab2e8a998a3bfe3bfe0c1e8a7a8a7c1f0e8a22e8a05fe28a0e78a8a1a8a8a2a2a0e8a1008a7b3f1e8a000e8a01e8a70dc0005fe49fe49f,0xe2ad3a2a2e3a1e2a2e70e2ad0e2ad0e2ad5a0a5ad0a1e3a0a5a5a0a1e7d770e0ad1e70ad5e1a5a7aaf7e1a6603fe66fef0a5a5a0a1e3a3cff3a0e70a0e1a215f1a5a2a5a80a85a2a0a1a1a0a35a1c0a1c5a30a4b0a5b0a5b0a4b0a4e1a7aaf1a1a0a35a40a45a30a2a00e4c02a7b9fd04c0dd02ee3a1e7d6e74bd3e7d2e7d2e1a7ebf7e1a7ebf5e3a6e71a1a04c06fdf40304032e01e3a3cef3a1e71a274f1e1a67a6d5e31e7d2e7d72e14e1a117e1a76af2e3682f7e33cdf0e31e7331a1e30e1a2a0e340e3d0e3d8e34b0e35b0e34e1a33e1a09c0d5e3a1e7d2e7d2e74430e42a0e4d0e4d41e3a1e4d3a444e74d2e1a7eaf3e3a6e71a1a46e1a2e46fcf2e4467f3e43ccf3a44777e43e1a4a5a1e4a5a4a4a6e65a2e4a0e5a4a5a2e4a0e5a4a5a4a0a0e5a115a0e3a5a5a9a0a5a0e70e5a10e5a1a5a5a1baba5a79cf5a5a03fe0e0aab0e0a03fe03fe0aab0a0a0e3f3caf298fab7e9f03fe0a0e81e0a7a883eab0a7a0a7dff0a5a0e0a13a3a0a9a0a0a770e0a1a1a0a0e2a0a0a1baba0a2a0a0a80a81a0a0a2a2a803fe03fe660e03fe63a661767669a60a03fe03fe6602fe1e61a602fe02feae679df0e69602fe0e602fe602fe602fe693e60e4a0a4a0e0a0ebffe4a4a0e0a71e0a9a1e4a0a4a0e0a1a4a4a2a4a4a0a0a4b6f0a1ba0abffe3c9f297f4a7e8f4a0a884a1e0a1a0a0a2a0a0a1a0a0a2a0a0abffedbdb3e4a0a7,0x3fe6d668af6d646af62a60e4c67afedd64c6dd02ee3a1e7d6e79d3e7d2e77fcf1a1ab3fe1a1ad4e3a6e71a664c6703fd65dbf64c5f6d2e61e3a3dbf3a1e71a81ff1e1a67a6d5e3a1e7d2e7d1e7112e1ad7e1a76df616702f168cf0e646cf12e3a3daf3a3d9f3a3e70e1ac0fe0e1a6bfe681862a1d65dbf1d646af15e3a5e71ac0fe1e1a69c6d5e3a1e7d2e7d2e72a60e9c696fed68af6d64c5f6d65e3ad3ad3a5e77f0f1a1ad3e3a6e71a1ac0fe1a1a76cf69c6701f700f68bf0e646bf62e3a3d8f3a3d7f3a3e72e1ad2e1a90e6996658fe96992e60e862e96807f0e6802f0e60e860e9ce690e6d160e3a619960e7661a662a662a661a661a661662a661a2e6120e8224e81efa2721e9228efe3e4a24a22a221a222a221a0e4a24a4e2806f0a22801f800f221221a222a221a220e82e20e82686f4c3f216283d4f24a4a227fbf7f6f2be80e7d8e964fe971e9777edf0e77acf0e72e80e76e977805f0e77fff0e72e80e7ce96fff9685f5d7ffffecefe1e8cafe81e977276f721bf2e77faf77f5f0e71e95eea3e973e96efe971e9777ecf0e77abf5eea0e76e977804f0e77fdf5eea0e7ce91e61eea3d2fea1e977275f721af2e77f9f77f4f0e71e3a1e7d2e79e1a7efe165fe11e3a5dfe3a1e71e1abe2a1a3e2ad2e8d89e3a5e7d80e71e92e7803f0e77fcf5e3a8e770fe2e8115bfe166fe11e3a59fe3a3e7177f0f0e7d0e2ad,0xe88e33a1e73e1a40e32a0e3d0e3d0e35e3a5e78e1a00ee8771e972e800ee1a4e80e4d0e4d45e3ad3a43a5e75e1a88ae43a1e76e1abe82e9cacabe98e2a5e9696f004daf000e803e4f81e91e2a00ee8300e93eca94b03e2a1a0304040300eee8112e9caca1e90eca02ee902ee2a4e91695f0a14d9f4d8f142114d1188113e3f10e911e2a00ee8caca2e96e8ce14406ee1441144114411440d0b0e401c1c0e404b4405b44b08e2a00ee8551e956e8ae2a1e8de33e2a40e31a0e3d0e3d8e34b0e35b0e38e2a1e9668fe6e82e92837f7e958fe2834f6282bf620e823e962693f664d1f660e86f8fe899620e62968fe0e96d8d5e822e9279d9921a22a26ffe21a2d6a6fe2d6a9fe268fe4e9d04ee822e92836f1e927dce98efe2833f832f282af829f22a21a27afe21a20e825e9707f2692f691f5e0f4d0f4cffd7febdfe2ddddb7fe21e83e1f80e922822f81cf29e897e71e9690f5dff4ccfd0fe1e83e0f81e71e900ee7be80e7d9e964fe9831f7828f70e875e9706f968ff5def4cbfcdfe1e83dff81e97821f81bf7d99d5eeaca7e776ef99705f68ef5ddfedfed9fe1eea3defea1e7d2e79be79eaa3e974e96efe9830f7826f70eaa77e968df5dcfecfedbfe1eaa3ddfaa1e97820f81af7d603fe6dd5e3a1e7d0e766d2e7803f1e1a6b3fe7e1a6603fe6704f1e60e3a63dcf3a1e71a66814f666ffe603fe03fe862ad8e3a5e71ab,0xef9a9a2859f80e9a29b9bbe9a2854f9a9a284ff9a9a2aeaa1e9a2da4eaa0e9a26efeaa1e9a7d4f0e9a798f202eeaa269cfda4e5fda1eaa3ecfaa0e9a229bf2e9a1fbf2aa9a2863f9a9a285cf9a9a2858faa0e9a29b9bbe9a2853f9a9a284ef9a9a2dd8a8ad0a4e4ffe1ca0c0a0cdcaca0e0ad0a10a0c10e2a180cf2a117d3f8e2a10a1a8a80a88a1a0a0e13e4ffe114b0a5b0a5b0a4b0a2a7d3f5e2a0a771f8a8a10a14e3f14ffe4ffe113ebf10a0c0c129af0e2a1140a114d111a088a801a8ad08a0dd0e2aae2efe0011ecad5eca04bd1eca00dca0e2efe11e2a80bf6e2a797f5e2a797f2a2e2efe0eca1e2a010140114011e012efe2efe113eaf101011e2a1faf2adaaaadcaaaaaeadcacaeaaaeadaa1e2a80af2a2a7d2f5e2a06fe0bea0b06fe0b06fe0baaeaeaaaaa1e2a0b770faaaa369bf34e2f3aaeaea3299f1e2a30bd333e9f0bd8a8ad9e5d2e5d51e31e2a809f2a2a7d1f9e2a76ff5e34e1fae35e2a1a0e340e3d0e3d2e31c2e33e9f0e34b0e35b0e32a39e2a08a0d5e11ecad2ecadca1e11e2a808f2e2a796f3e10eca1e2a4114411441144110e41c11e4d10e411441146e2a0e44e1be42a2a2e41e2a15ee8771e90e75e9772e80aee1a1e8699f0a5a4ddf5a0a40a35a45a30a1e3a3e7f3a1e71e1a15ee80e75e90e71e972e80aee1a1e840304030698f004dcf001e3a3e6f3a1e71e1a00ee8771e972e800ee1a1,0xf9a86df9add8a8add2e8a18a1caca8a8ad2ecadca18a8a188fe8a88a88a1a8a0e2a2e4ffe8a114eca8a776f8a8a16a6f14edf14ffe4ffe113f3f10eca16a3f8a11dd1180cf2e2abbfeae2abbfe2e2a86bf2a2a1a8a98a98a76fe8add8a8add0e2ade2efe1ecad6eca9d3ecad2eca775f8a8a1dd114eef8a116a5f14ecf11e2efe3f2f2efe1eca80bf2a2abbfe2a2ad3e2a878f2efe8eca2a2a871f2e2ad88dcaca88d2ecadca06fe88106fe106fe10eca1774f8816a4f14ebf10eca11d113f1f180af2e2ad3e2a82e2a86af2a2ad8a8ad5e1ca6a9a6adcaca6a9a6ad9a1e1773f5e14eaf9e175fe0e190e1d0e1d2e182e13f1f0e190e170e10e2a809f2e2adae2a5e12a2ad8a8ad5e11ecad2ecadca1e11a0e180e16a3f0e14eef2e182e1d0e12eca0e1772f5e14e9f9e10e2a808f2a2ad2e2ad18eca3e13e2a991e2869f0efa1e258fe0e4a24a20e82e269ff4e8f83eff24a4a0e2867f866f20861f02285bf820e85e2856f000e2921120e3a22922770e21a222a222a221a221baba22a221a201a222a2a020e8222e81efa2721e92e28efe0e4a24a22a221a222a221a220e82e269ef4e7f21ba283eef24a4a0e2865f0a22860f85ff221a222a221a222a2285af820edb5e2855f2850f2dbe89a2d3e9a3e80e9a264fe81e9a7d5f0e9addfe24e85e9a20e8269dfda4e6fda1e83edf80e9a229cf2e9a1fcf289a2864f9a9a285,0x4eeec0aa0fed99dd7e8ffe0e74bdd0e9d2e8ffe891f890fcaca7caca835f7ca7ca7ca7ca7ca7ca7778f735f99709f708f6b2f5eaf50cf478f1e8ffe3fdf8ffedddd7caca71e9057fe6eaa2e92fc8e94a4a0020eaa25e902f9fe00506f000eaa0f6feaa990204a02957fe0e90daad5eaa0d9d2729a09a270d0b5fe0d0acfe057fe4e9d02eeaa28a1f4e922eec02ee94a4a24a29a2729a274a4a24a26e926b0f0a5e9f505f504f0aa8fe2ddddc2fe21eaa3fbfaa0e9224a4a21e9d6eaa3e97eef7d6f7aef79af1eaa1e96aff5e8f501f477f1eaa3fafaa29df277f238f1fdf4e95b03ee977fe6e80e922895f992893f9e926aef6adf5e6f4fbfcbfedefe1e8f7fe82e958fe288ff88ef2887f886f287df1e82e2877f2870f2977fe1e9d1d4e8122e92ca9d9921dbcfe2dd122a21a288fe22a277fe4e8d08ee82892f1e92cad6e924e826acf6abf5e5f4f9f4f8fd8feaffe21ddd121e83f8f80e9288efe288df88cf2885f884f21a22a276fe22a287cf1e82e2876f286ff29e81e96aafda4f5fda1e83f7f87deca1e91eca9e97dae8998d3e96e86a9f5e4f4f4fccfe1e83f6f80e99a864fe888bf9a883f9a87bf1e82e9a875f9a86ef9ad99d4e116fda777f99da6a8fda4f1fda116f116fdada3f5fda7decadd3eca79aeca79eaa2e99aca7e9d4fe5e3f4f0fdafe1eaa3f4faa2e96efe988af9a881f9a87af1eaa9a1e99a9a874,0x5efe4e9d02ee829928cbf8caf3e92ecec04ee94a4a24a29a2729a274a4a24a24e926b6f0a5f0f52bf52af0aaafe2ddddc7fe21e8403f80e9224a4a2dd99dd5e4cfe894f868f99838f811f7eff7d8f7b0f79bf1e4cfe779f9970af6b5f5eff525f479f1e4cfe402f4cfe29ef278f239f1fef5b8b3f993bfe3bfe0e4b1e4cfedddddddd98bef0e979fefa5e4efe893ffa99837f6600fa4efeaaaafa099fa6b4f00512f004efe4efeaa0f5fe4efe660faa0fe1efcfa98efc00faec79fefa0e9dfbd3e4efeaafb07faca0cafa7050a7fe0d0502e9d9eaa0a3e90a24feab0aab24feab24fe1e90a5ecf511f0a1eaa400faa24feabab24fe8b6f93bfe4e9ae3bfe0a0e9ec99fb0e950e9771e9caca1e950e9d0e95b5b1e94b4b5e9fc3e98bbf00eeaaca9dc990dcdc7973e92e5adc5adc5ad1e9052e91e00eaa03fffaa0dcdc5a8aaf947fe5e98e47fe00dc79fefa0e9d9fcdfa990acec5fe0a892ffa99836ffa0afa36fe0aca0a7facafa736fe36fefa36fefafa99fadffe0a5ebf510f50ff0abefe0a5ddd50a1ec5fe3fefc5fefa36fe36fefa8b5f8b4f3eec0a2e9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 := dS 347 [0x2355a106482355a1074823ac41074823a1d4107482afd35410088de4823541008482323e541008c1e482354100861d23541074861d2354100895d482354100824c3541074824c354100845d4823541008a9482354172e6d5410629dd54106d3e235410723cd354107fdd2541062f5d5410675e2354107dae235410723540813c748235408174823540810080b2340810723b9408107f9d235408100872d2354081008235408128d008215d354081008a4d235408100869235410769235408100823541e9072354081e900883d235408100848e8234107e8234081072343d41064823184107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1923) (nx := stop_x_7) (dH stop_P_8 2259 2513 [0x8a4f5d53c5dd3c898f83bf1d1d226c2f0a6c1f550f0ad2da1fe32326fe26fe412f26fe411ffafa0e299299d0efedbdb550f90bfe0bfea1fe1e26fe92dececfad2d2d4ad4ad0e2443b0e416fe463b60bfe32e4844e0bfe2e4d43e0bfe8daf3b3b4afe8cff3b5b44afe2e44b43b48b8f4afe64afe8a3f3b1e0bfe897f6a66a83af62a2e41a2e61e0bfe1e6a1e470cf5e447df3e4410f0bfe0e44afe5e4200f423b3b203b3b00efe3bbb0adbbbdb0a0026fea1fe26fe3b3b2e0bfedd2e0bfe8d9f8cefecdfa2fa9d28b7f8a2fdd6a3b6add3b896f839f4a24a2ba6ba61e26c0f0abbbb0a420d8e3f28e2f0bfe0bfe40ff0bfe40effafa2e20a20a0a20ec6fe220a0a251e2d4e20a0a54ff2323d2dc6fe40dfd5fe226f3f0a2422c6fe26fe26fe6e226fe22e98dfe6e82e94a4a24a20e821e96bcf6bbf5f4f538f537fe1fe1e8f3fe824a4a22e93efcbe98dfe1e9d8d5e8272ca2ca2725db6fe2dd520efc6e98dfe4e9d02ee822e94a4a24a2ca272ca274a4a24a21e96baf0c5f3f536f535f0cadfe25ddd521e8406f824a4a22e93eec0e95eecbe9beaa3e978e97ca7ca7ca7ca77e96b9f5f2f531f47bf1eaa405faa1e97caca72e95efe8e89928cdf8ccf9e92895f9869f2e94a4a24a20e825e970bf26b8f6b7f5f1f52df52cfe0fe1e8f4fe80e9224a4a295efe1e9d8d5e820e92725b5ba0fe29a2729a29a272ddb9fe2ddaefe2,0xe2bfe80d20d2e22e0de828dfe1e25efe0efa2fc21e92277fe1e268fe4e299286fe8cfe28fef02898fe992d820edb22922ecec4e2d2d2912f20e9d9fcd20e9cec9fe2899f0e283df4a4a24a2ca272ca274a4a24a229926c6f0a5f8f556f549f0a904f258fcf8e9f8e8f521ec9fe41afc9fe24a4a28b5f8b4fec23e9aeec2911f4e9d02eeaa28a1f9928cbf8caf99ececae94a4a24a29a290bf29a2908f4a4a24a26e926c5f0a5f7f555f548f0a903f28fbf8faf8e7f8e6f8e4f21eaa419faa2e9224a4a1e20a20a0a20ea3fe220a0a2ca1e29a1e20a0a90af221220a0a554f21ba2a3fe418f24a7e8f22865f0a21a22da3fe20edb5e2dd22dd2e26228a20e8c1efa271e2d2e4a2d20e8c0e4a0e26c4f553f28f9f628c417f4a22e4a24a22a0e4a24a2922ecec3e4a24a5e2d24a4a0e21a22ab24e120f0e2ec1e290efa2ca1e29a4e4a210e2907f0e4a1e24a4a26c3f552f21ba2120f416f4a1e2620a0a20e8c220a0a271e2d2e24a8c8c22d2278ff22806f0a22a21e8c3e20a0a551f28f8f628c415f24a2dd1e20a20a0a20ea4fe220a0a2d1e2d5e2bbbb8f7f28f6f4202a4fe414f66af22764f0a2322da4fe20e0bfe3e2d0e2d0e20bfe28fef7a7a26fe9e58d1f2e58a5f55e183cfae177af2e36bdf9e3413f4e50e12e346fe0e340e3881e349e34b4b1e35b5b1e31a1a1e32a2a4e38fdf3c3cddd3c3c1e26fe8dbf8d0f8b9f,0x89bf607b0208fe0e07b0e040fe40fe7b00d40fe00fa07b0d600d602200566f2e60e0914f0e0d40fe040fe40fe7b00d7b00d6a0e6baba030e0400924f00201e200e21e020e032b0552b00d20553e2030e0d005baf206e1f00d2b00e800920fcfc200d200d21e04001e88bef2e91e81e5a1e80e95a1e01e8f2fe81e96605a0e8d2e8990d91e5a2e02bfe05ee891bfd02ee8771e972e800ee1a1e86cbf5fbf560f481f1e3a425f3a1e71e1a8e812e9cacabe96e2a4e916caf155ff18811424f10e911e2a00ee8551e956e8ae11e8336c9f7e3423f8e32e80e344fe0e348e34b0e35b0e31a0e32a3e303ee88bdf2e96e82e61e81e94e844034402afe01e80e40d80e405b4404b4402a4401a4882e40e0480f2e40422f89e408e812e9caca9e916c8f155df18811420f10e911a04ee2a00ee8771e972e800ee1a1e86c7f5faf55cf47ff1e3a41ff3a1e71e1a03ee88bcf2e96e82e61e81e9881e405f9f44000e8be42e844034401afe440d0b0e401c1c0e404b4405b4401a4402a2e4000ee8551e956e8ae11e82e355bf3388ce32e80e340e328fe8e34b0e35b0e31a0e32a3e392bfe5ad9dde83e98bbf2e9913fbe91e5a0a0a5a909f5a0e85a0e95a6e08fff00a0e8041df81e96605a0e83e2bfe8279fefa0057fe2912f0e2911f22bfe884a4a002e22bfe882e282fe008bfe0e08fdf022bfe2bfe8099fe2bfe0fa0204a023e82d0,0x930f0927f0925f0991ff990917f25e42fefc0e2a0fefcfcfa099242feaaaa289ef0e2841f4a4a00242feaaaa2e209026cff00568f0042fe42feaa042ef42fe0fa0204a02ec917f2990dfbd3e42feaafb00e9272ca0ca2705092ff0926f050261e26220e60e25e2b1e29e622662d2b20e3a22d22770e293af0e21a222a2e62201e20221e2b0e22e0220e012b006fe06fe2b009a20caca200d202a23e07b6f20861f00d2b00e800920fcfc1e22e01a0022b1e22b1e25e2b3e26e604a020022b2b211206fe06fe2b219a22caca0e21a0e2110936f201baba1201e20221e2b0e22e0220e0d2b03a3a2b00d20772001a200d22e07ccf20802f00d2b00e800920fcfc1e20d0e0d0e02a0e07a0915f9e58d6f2e58a8f55e1840fae177bf6e3563f00ee13335fe0e380e341e3883e31c2e342df0e34b0e35b0e31a0e32a3e320fe0e08dff8d5f0089df6fafa00567f2e60020fe0fa08fe00880e0174f174f20fe0042cf174f00fa020fe1e600915f0e03300e500d20fe00e50e611092ef0e0300400201e200e21e020e0d2b0136f136f2b00d200d3e20d0040e0565f2075cf00d2b00e800920fcfc3e20e030e07b0914f5e40fe8def7b7b6a8d4f7b8bff6a008a7f7b1e40fe89cf6a66a83ff2e66a66a61e6a40344014fe440844034401c1c0e40d0b0e405b4404b4402a2a0e401a1a2e4070df405fcfbe4027df3e407b0e08ddf8d3f0,0x51feaaaa916f51feaaaa3aa351fe38e1faaaafb8d8faa8c1ffbaafb8acfaa0efb38a0f1aa1843f812f17d9f179ef2e1fb1aa77cfaaaa36ccf3564f33d3342df3aafbfb1e13aa920faaaa0919f22aaaa21e2b8e0f0e28d7f28c0ffa008abf2fa2fa289ff0e2842f4a4a0024a24a2e20aa026d1f0056af0e0d2b042cfd0fa0204a02916f919f24eaa940faa93ff2fb093effb93df2aa093cf21012938f030931f0928f0301eaa0918fbeaa2fcbeaa4a4a0029eaa026d0f00569f000eaa042ff0eaa0204a02aa918f0eaa0daad5eaa00efc293bf29a09a2937f0932f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 426 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[17,8,18,6,7,5,0,16,28,43,3,10,41,98,20,59],[79,74,77,78,120,85,125,80,62,101,81,53,172,92,137,161],[190,213,199,250,195,70,93,251,200,678,576,164,779,549,849,780],[550,577,677,850,551,575,244,245,21,609,552,647,616]]
def stop_d_9 := dS 241 [0x482354107a923541072354103c7235408107e823410623184106a8234106235841063825410638235410766d2354107235410bdd722854106228354107ba2354107592354107235416a072893541070a235410716d235410723541092d749235410778235410788235410723541707d823541076235106ab23541074a2354107232b541078a2354107]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 426) (nx := stop_x_8) (dH stop_P_9 449 2233 [0xf7c7ac6c0efa720effa7ba76a71e5f71c7fdd373dd7dbac6cdfad5efa76a6a1eba97d0dd27d2dd07da7c7dddd0a50a50a50a5d0abb0adbbd0abb0adbb0e0a5d6d6dd6d6d5eecd5d5ddd0cbc3c50e7b5520df7b20cf1e0a1e65dd353dd5da0cbc4e7b599d0a2a52a2ad0a95d0d625d2d605db3c5d73d37dddddddd0c7bbc8eda7dd3edad8a5a8ad5a2ad8a8a5a78a79d5a5ad8a5a8ad5a8a5a8a5adddddd2d07270ddddd1eda5a8a8a5a7d7d7cfa7d7dd22ef22df22cf1eda720bfda20afda78a75a71e4f71c6fdddd0a50a50a50a5d0acb0adcbd0acb0adcb0e0a5d6d6dd6d6d5eecd5d5ac6c3c5ddddbdb55209f1e0a1e65dd353dd5fadd4edb590a2a52a0a95062526057bd5ddddd0b7a0bd7ad0b7a0bd7adddddddddd7a0b0b7adddddddddd7a0b0b7a1f4f1e3f1d2f1c5fdddddddd7a0b0b7adddd0e1bdddd5e1a1e4d2e4d41e1ad2e0d3e1a6e400767676761e1ad1a1e401e2f2e0d0e030e0d0e0d0e0d1a1e01b1b1e090e02a3e0200dddd5eab844a4d8844a4d4a1eab1e2d22d8e20d5d5d5d51eabd0a0a4450d0e200d0e230e2d0e2d0e2ab0e21b0e290e22a3e20e0dddd4e5b60e84d1e84d85b5b462230e2d0e2d0e2d21e5b1e2d5b6e82e2d2e2d02e5b0e84e2767676765b5b66d67446002e201c4f0dddd5e1a1e4d2e4d41e1ad5e0d7e0d5d5d5d51e1ad1a1e42e0d0d0e030e0d0e0d1e1a0e01b0e090e02a3e0200,0x844a4d8844a4d4a1e6b1e2d22f5fbe22d2f62b6f6290f6247f61e6b216f6b4a4461f5f2e2d0e230e20226b0e21b0e290e22a3e2d0e2d0e2dddd5e1a1e4d2e4d41e1ad2e0d4e1a6e4002d1f2c5f2b5f2a9f28ff272f246f232f1e1a215f1a1e401e8f1e0d0e030e020e1a0e01b0e0991e02a2a4e0d0e0d0e02230e2d2dddd0e0ce1c6844a4d4a2a242e291e844a4d4a64a461e2d3e2002e0f002e1c0e80e202d0f62b4f6d2e2d228ef6245f61c1c66214f64a4461e21caf0dddd5e1a1e4d2e4d2e4d6e0d7e0d0e030e024e1a5e43e02cff2c4f2b3f2a8f28df271f244f231f1e1a213f1a1e40e01d3f1e0d0d0e0d33d5eaad3b33d1d3b13bd13b331dd33dddddd1eaa13b3b132c3f337fb8c7270f7230faaaa37212faa73b7171e7f71c9f9bfb8cddfc7dd01fe7daad5eaa7111e3b970d272d0733701ee3d2e17e36d6d0e351e13d1e3528cf5243f53355211f1e0a1e650e3dd0e35dd8e35990e352a2a0e35d00e35d20e359b350e1d1e17d2e1aa331e17d8e32a3e1796e1d6e1d121e17d104e1dddd1e32e1aa3e12a7f1726ff722ff0e37210f31e171e6f71c8fd33d2e3535d0a33d1d0a10ad15335d633dd6d6d2e60a61fb8c0e3d328bf5242f59b9b5520ff1e0a1e65aadddd02fe5dd00fe54e9b590a2a52a0a9506252605335dddddd5efadba6abad6adba6abad6aba6aba6adddddddddd1efa6ababa6a7d7d26ef26df26c,0xbf1cefd33d5edc334f848318f4848484842daf332b0f29af27af255f23af1edc220fdc488492a2ad00ee2ad33d5e8b2a99d8e9333f329f33317f30ef302f2f8f2ecf2e3f1e8b1e92d9f332aff299f279f254f239f1e8b21ff8b1e91f8f1ebf1daf1cdfdddd5ecc332f848316f4848484842d8f2c6f2b9f2aef298f278f251f238f1ecc21efcc4884d2e2a9be2ad11d5eebd2e92a3e9331f328f11315f30df301f2f7f2ebf2e2f1eeb3e92d7f112adf297f277f250f237f1eeb21dfeb1e91f7f1eaf1d9f1ccfd33d5e3ad838d1d818d11e3a2d6f332acf296f276f24ff236f3a3a3321cf3a18812b5c2cd2d2d0e3a31e82d2d2d11d5e3a8114d88414d10e3a111e25c2c1e22f6f0e22e1f24e3a1e80e2122d5f116295f624ef61e3a21bf3a14461f6f2e21cbf0022d0e2d0e2d3a1e21b1b1e290e22a3e2d0e2d0e200ee3441e142e301ee01e3294f275f24df235f1e1a21af1a1e41e0200d0e0d1e1a0e02b0e0991e02a2a1e02b0e0d0e0d3e0d2e2d03ee362a242e295e1884e1463a223e1ae20d2e2d1e16293f624cf63366219f614460e20d11d5e2bd0e1d1d414d141413a5c2cd0d00e2b1e402d4f112abf292f274f24bf234f1e2b218f2b14410dd0d33d5e1a1e4d2e4d2e4dd000e300300f0e02eaf5e1a5e40e0200d0e0d5e1a5e43e02d3f332aaf291f273f24af233f1e1a217f1a1e4001e9f01d4f2e0d0d0e0dddd5e6b,0x135cf0e19c4c5eca344f0e1341f133ef9a19a339f19a19a1336f32bf1131af310f306f2fcf2f0f2e7f1eca19a9a12dcf112b2f2a0f29ff27ef25df25cf23ef1eca224fca19a9a11fcf1eff1def1d1f4b9c4c0e1dcad6eca91d19a9a2a9ad9a110d2d2d0dddfcddd02fed3d02ee333df2e17e3305f2fbf2eff2e6f1e31e11e329ef27df25bf23df1e3223f31e11fbf1eef1ddf1d0f0e34b7e3991e32a2a1e3d01e3d21e3d0e3d0e31e1ca3e1353f00ee32a4e196e133cf6e1d122e1d104e1304f2faf2eef2e5f1e31e1d2e1d2e129df27cf25af23cf1e3222f31e11faf1edf1dcf1cff9c4c0e1d1cadd0e1de4b343f0e1340f133bfea1ea338f12adeaea11eaea9d11ea1ea1335f32af11319f30ff303f2f9f2edf2e4f2d0d2d0d1e4b1eaea12dbf112b1f29cf29bf27bf259f258f23bf01feddddd00fed1e4b221f4b1eaea11f9f1ecf1d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 31 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[43,41,53]]
def stop_d_10 := dS 7 [0x2354106]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 31) (nx := stop_x_9) (dH stop_P_10 449 58 [0xdddd5e2d101d0d101d01010dddddddddd1e20110dddddddd1e2d20110dddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 508887990328557738
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 41) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128864__k13

theorem PEqualNP.Outside.V_meta_128864__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128864__k13.upper, PEqualNP.Outside.V_meta_128864__k13.lower⟩
