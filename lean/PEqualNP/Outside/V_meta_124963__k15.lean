import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124963__k15_aux
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def Fy (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q5 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fy bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q5 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q5 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma B9 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K1 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B9 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F2 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma X3 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ez {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B9 (F2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma En {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m8 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Eo {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m8 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ei {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m8 bop uop u un h s) (hs:q5 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using X3 (En hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using X3 (Eo hr ha hz) (ce z e)
lemma Ej {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ex {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ej i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Ed {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F2 hb f⟩)
lemma o3 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Wy (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Wz (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma Y0 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J7 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fy bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J7 bop uop false ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\J7 bop uop true ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n8 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Xf {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Yf {k j:ac} {s0 s1 i2:ad ℕ} {z1 z2:ℕ}
  (h1:q5 bop uop k s0 z1 s1) (h2:q5 bop uop j s1 z2 i2)
  (v:¬ J7 bop uop j z1 s1 z2 i2) :
  (∃ s' ⊆ s0,q5 bop uop k s' z1 i2) \/
  (z2 < z1/\∃ sm,q5 bop uop j s0 z2 sm/\q5 bop uop k sm z1 i2):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[Finset.mem_union,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[Finset.mem_union];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def G0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G0 xs ys)
 | _,_=>False
lemma Xe (d:W ℕ) {xs ys:W ℕ} (h:G0 xs ys) :
  G0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Yr:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G0 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[List.eq_nil_of_length_eq_zero h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def r4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q5 bop uop false s0 z sm/\r4 bop uop un zs sm s) \/
   (0 < un/\q5 bop uop true s0 z sm/\r4 bop uop (un - 1) zs sm s)
lemma Xp {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i2:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:r4 bop uop u2 q s1 i2) :
  r4 bop uop (u1+u2) (p++q) s0 i2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yg {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i2:ad ℕ} {z:ℕ}
  (h1:r4 bop uop un p s0 s1) (h2:q5 bop uop isU s1 z i2) :
  r4 bop uop (un+isU.toNat) (p++[z]) s0 i2:=by
 apply Xp h1
 cases isU with
 | false=>exact ⟨i2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wq {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xb {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r4 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i2:ad ℕ),
   m8 bop uop u un0 e s1->r4 bop uop un1 p s1 i2 ->
   m8 bop uop (u+p.length) (un0+un1) e i2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ei hr i;have d:=ih (u+1) un0 un1 sm i2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ei hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Wt:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r4 bop uop d L f e/\q5 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Xn {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ G0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r4 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q5 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    J7 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J7 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Wt prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Yf zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        X3 (Xb hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ed w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B9 (Ez zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ex zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Ej (Wq u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:G0 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Xe prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r4 bop uop (h+n.toNat) (l++[z2]) s0 d:=Yg x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Yj {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ex h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Yr t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Xn hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aE {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aS {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma I9 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 aE L f c h1 h2
lemma n7 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 aS L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aH {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ft {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S0 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o8 (x:ℕ):c7 x 0=x % 64:=by rw[S0];simp
lemma o7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[S0,S0,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o8,o8,o8,g]
    | succ l=>rw[o7,o7,o7,h];exact f l (dc hl)
lemma l8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o8] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[o7] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o8,o8,o8,f]
  | succ l=>rw[o7,o7,o7,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma u6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o8];exact h0
    | succ l=>rw[o7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma Q2 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,c7 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o8];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o7];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ah {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n4 n
lemma Y7 (L:ℕ):n4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma J0 (L l:ℕ) (hl:l < L):c7 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[o8];omega
  | succ l =>
   rw[o7];have d:(1+64*n4 L)/64=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ws (L:ℕ):f8 L=32*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n4;rw[ih];omega
lemma Ya (L:ℕ):shiftRight (f8 L) 5=n4 L:=by
 change (f8 L)>>>5=n4 L;rw[Nat.shiftRight_eq_div_pow,Ws];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K4 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fg {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Et:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Ze {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Z0 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma Y6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z0 (a&&&b) a
lemma Eu (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Y6 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fq (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma r3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J8 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ep {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Eq {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J8 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Eb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e7 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e7 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[u7] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bo,bn,cm];exact p
           . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bn,cm];exact k
           . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ep av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u7,u7,J8 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j9 M' av (z&&&M'):=by
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
    . rcases Eq z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w6 l
lemma Aa (l:W ac) (i:ℕ):(w6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w6,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w6];cases b
   . simp
   . simp;omega
lemma T1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma dJ (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.1<;>simp
lemma dI (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=w6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.2<;>simp
lemma Fe {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[dJ,Aa,Fe]
lemma t1 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dI,Aa,Fe]
lemma bA (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma bK (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma aY (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t1,t1,t1];split_ifs<;>simp
lemma bG (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t1,t1,t1];split_ifs<;>simp
lemma bB {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma aZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t1,t1]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ad (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ad (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ad (p,q)).map fun q=>(p,q))
lemma Y5 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t8 M d cells<->pq ∈ K6 M d cells:=by
 simp only[t8,K6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Ad (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Z5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t8 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Y5] at e;simp only[K6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:J->ℕ->n6->n6
inductive e5 where
 | nil:e5
 | cons:J->ℕ->ℕ->e5->e5
inductive d4 where
 | nil:d4
 | cons:J->ac->ℕ->d4->d4
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def P0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Av {α:Type} (n:ℕ) (f:ℕ->α):P0 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i1 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A6 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma bC (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aM (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A6 ls a s=true:=by
 unfold A6;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only[g3]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e6 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z9 (d:ac):c8 d []=0:=rfl
lemma n9 (d:ac) (w:J) (ws:W J):c8 d (w::ws)=(e6 d w)|||c8 d ws:=rfl
lemma z5 (d:ac) (l1 l2:W J):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z9]
 | cons x xs ih=>simp[n9,ih,bk]
lemma Z2 (d:ac) (l:W J):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z5,ih,n9,n9,z9,cs,bl]
lemma l9 (d:ac) (ws:W J) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[z9]
 | cons w ws ih=>simp[n9,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c0 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i2::_=>lor (e6 d w2) i2::e
  | _,[]=>[0]
lemma Zp (d:ac):∀ ws:W J,
  G3 d ws=match ws with | []=>[] | _::tl=>c8 d tl::G3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G3
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=c8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (c8 false ws);rw[ih]
lemma j7 (ws:W J):c0 ws=c8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c0 ws)=lor w.s1 (c8 true ws);rw[ih]
def q8:W J->n6
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q8 tl)
def f4:W J->e5
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (b4 tl) (f4 tl)
def F9 (l:n6):W J:=n6.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Y4 (ws:W J):F9 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F9 (q8 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Au (ws:W J) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma S6 (ws:W J) (k:ℕ->e5->ac) :
  Au ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c0 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d4
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f5 ck tl)
def k8 (l:d4):W J:=d4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k8 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (f5 ck tl)=w::tl;rw[ih]
def Ar (pz h:ℕ) (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S1 (pz d:ℕ) (ws:W J) (k:ℕ->d4->ac) :
  Ar pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c0 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ac (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fh (ws:W J) (k:ℕ->d4->ac) :
  Ac ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c0 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def S9 (ws:W J) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma S5 (ws:W J):∀ k,S9 ws k=k (b4 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change S9 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||d9 tl
lemma K3 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma R7 (l1 l2:W J):d9 (l1++l2)=(f6 l1&&&f6 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f6,d9]
 | cons w tl ih =>
  simp only[ci,d9,f6,K3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma R3 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,K3,ih];simp[f6,bl]
lemma Z7 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,R7,R3,ih];simp only[f6,d9,cs,Nat.and_zero];rw[bo,bl]
lemma Z8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma J1 (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W J):∀ s d k,
  t6 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t6,f6,d9]
 | cons w tl ih =>
  intro s d k;change t6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,d9,i7,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Fr (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Zg (ws:e5):∀ s d k,Fr ws s d k=t6 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m5 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w8 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w8 d w|||n5 d tl
lemma Q9 (d:ℕ) (l1 l2:W J) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Y3 (d:ℕ) (l:W J):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q9,ih];simp[n5,bl]
lemma Ym (d:ℕ) (ws:W J) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(w8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def o2 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma R6 (d:ℕ) (ws:W J):∀ e k,
  o2 d ws e k=(ws.all (m5 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o2,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o2 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o2 d tl (lor e w.a0) k) (o2 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m5,w8,n5,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K9 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Zf (d:ℕ) (ws:e5):∀ e k,K9 d ws e k=o2 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (K9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (K9 d tl (lor e w.a0) k) (K9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=t6 ws 0 0 fun _ d=>let e:=xor f d;o2 e ws 0 fun g=>beq g f
lemma K2 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m5 (d^^^d9 ws))&&beq (n5 (d^^^d9 ws) ws) d):=by
 unfold l5;rw[u9,R6];simp
def Y8 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Fr e i2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o2 d i l fun c1 =>
    o2 d j c1 fun c2 =>
    K9 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A7 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q1 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  Y8 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (l7 d)):=by
 unfold Y8;rw[u9,u9,Zg,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l7 d))|||d9 (l7 d))) =
   d9 (nw::e4 e f (l7 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (l7 d)).testBit r<;>cases (d9 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (l7 d))
 simp only[g3,Zf,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ab (ws:d4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Fd (ws:d4):∀ s d k,Ab ws s d k=t6 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (d:ℕ) (ws:d4) (e:ℕ) (k:ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Fc (d:ℕ) (ws:d4):∀ e k,z8 d ws e k=o2 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z8 d tl (lor e w.a0) k) (z8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def P6 (j m k l:ℕ) (e:J) (h i:W J) (f:d4):ac :=
 t6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t6 i s1 d1 fun i2 d2 =>
 Ab f i2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o2 d h (lor g e.s0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o2 d h (lor g e.a0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (o2 d h (lor g e.s1) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:J) (f g:W J) (e:d4) :
  P6 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e4 f g (k8 e)):=by
 unfold P6;rw[u9,u9,Fd,u9,K2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k8 e))|||d9 (k8 e))) =
   d9 (nw::d::e4 f g (k8 e)):=by
  simp only[e4,d9,f6,R7,K3,Z7,R3,h9,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f6 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f6 (k8 e)).testBit r<;>cases (d9 (k8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e4 f g (k8 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e4 f g (k8 e))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def P5 (k h g f:ℕ) (i j:W J) (e:d4):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Ab e i2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o2 d i l fun c1 =>
   o2 d j c1 fun c2 =>
   z8 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma P2 (g:ℕ) (nw:J) (e f:W J) (d:d4) :
  P5 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (k8 d)):=by
 unfold P5;rw[u9,u9,Fd,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k8 d))|||d9 (k8 d))) =
   d9 (nw::e4 e f (k8 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (k8 d)).testBit r<;>cases (d9 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (k8 d))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Ak (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 List.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   Bool.rec
    (Bool.rec
     (Bool.rec
      (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Fi (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ak d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m5 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ak;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma bM (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t7 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)) false (beq z 0)
def n1 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z 0)
def n2 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)
lemma Ff {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t7 d z ws=true:=by
 unfold t7;simp only[g3,bM]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Xc {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n1 z ws=true:=by
 unfold t7 at h;unfold n1;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Xj {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n2 d z ws=true:=by
 unfold t7 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fo (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x8 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:W J):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Al (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b4 l) (b4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i6 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let h:=sub f a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (t7 k tt ws))
    (beq (land f d) d))
  (A6 ls a.tt tt)
def C2 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Al k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J6 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (F9 l) fun m=>i6 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J9 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (F9 l) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K0 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n6) (f:W J) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (J9 o n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (J6 n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (Bool.rec (n1 tt ws) (n2 z1 tt ws) u)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let g:=sub (sub i a.c) b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (Bool.rec false
    (let p:=sub i b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (Bool.rec false
    (let q:=sub i a.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def R8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n6) (i:W J) (g:ℕ):ac:=n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) r [] g)) t i g
def A0 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (l2:e5):ac :=
 let q (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e5.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v9 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (l1:d4):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (k8 j) fun m=>i6 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def K8 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (k8 j) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 l tt ws)
def C0 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def C1 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 t tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def Z6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d4) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (k8 j) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Z9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d4) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (k8 j) fun m=>i6 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E8 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (K5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def F1 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (K8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def Q6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d4) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (K5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def Q7 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C1 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (K8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (K5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d4) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (K8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def An (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E8 l e d pz h ws a b j f i k g tt)
       (Q6 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (Q6 l e d pz h ws a b a j f i k g tt)
       (o5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def At (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (F1 i m e d pz h ws a b k f j l g tt)
       (Q7 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (Q7 i m e d pz h ws a b a k f j l g tt)
       (o6 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Z1 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4):ac :=
 let dA:=E8 s o k pz r ws
 let dO:=F1 v s o k pz r ws
 let m (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G5 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d4):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E8 m h e pz l ws
   let drO:=F1 n m h e pz l ws
   let doA:=An m h e pz l ws
   let doO:=At n m h e pz l ws
   t6 ws 0 0 fun _ d =>
   Ak (xor m d) ws
    (Ar pz h ws fun _ p=>v9 ls doA doO p)
    (fun v1 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Z1 n m h e ls pz l ws l1d))
  (Ar pz h ws fun _ p =>
   v9 ls (o5 m h e pz true l ws) (o6 n m h e pz true l ws) p)
  (beq o m)
def J3 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 Bool.rec false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j0 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J5 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 Bool.rec false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 u tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ag (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (Bool.rec (n1 tt ws) (n2 zc tt ws) z0)
  Bool.rec
   (Bool.rec
    (Bool.rec false
     (let y:=sub e b.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (Bool.rec false
     (let z:=sub e a.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    Bool.rec false
     (let q:=xor i j
     Bool.rec false
      (Bool.rec false
       (z2 q fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (Y8 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A0 ls za zb l2
def L6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d4):ac :=
 Bool.rec
  (v9 ls (fun a _ b _=>J3 h e d pz f ws a b)
          (fun a _ b _=>J5 i h e d pz f ws a b) j)
  (Au ws fun _ l2=>Ag i h e d ls pz f ws l2)
  (beq g h)
def L8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (Bool.rec (n1 tt ws) (n2 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 A0 ls y za l2
def S2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let d:=succ nk;Bool.rec (Bool.rec false (S9 ws fun h l0=>Bool.rec false (Bool.rec (R8 j k g e d sz ls pz f ws l0 [] 0) (K0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v3 i ws)
def S7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Au ws fun d l2=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (L8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Ac ws fun d l1d=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (G5 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Ac ws fun d m=>Bool.rec (C2 h j g d ls pz false i ws ws []) true (L6 h j g f d ls pz k ws m)) (beq sz e)) (S9 ws fun d l0=>Bool.rec false (K0 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v3 l ws)
def v8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 false d f ws,fun _ _ ws=>v4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x8 false h d f ws,fun _ _ ws=>x8 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S2 h d i g e (succ (succ k2)) ih0,S7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (v8 g d e h f k).2 ls pz ws else (v8 g d e h f k).1 ls pz ws
lemma Q4 (f e g h d k:ℕ) :
  v8 f e g h d (k+3) =
   (S2 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1,
    S7 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1
    (v8 f e g h d (k+2)).2):=by
 rfl
def A5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W h7:=if chkT then (if beq (c8 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n2 v tt ws else n1 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n a.s0 a.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n b.s0 b.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W h7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W h7 :=
 let tt:=xor h a.tt
 if !A6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::post,h,d =>
  F6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p0 (f g e nk:ℕ) (p:ac×h7):W (ac×h7) :=
 let sz:=g7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 false p.2.ws) g then
   (i5 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m0 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m1 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:h7->ac) :
  (A5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases chkT<;>cases chkS<;>cases beq (c8 false c) d<;>cases l5 d c<;>simp
lemma P7 (nw a b:J) (e f d:W J) :
  c8 false (nw::a::b::e4 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma z3 (nw a:J) (e f d:W J) :
  c8 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma Yh (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (J6 l e (shiftRight e 5) pz j ws a b k (b4 f) m n (q8 f) (land a.tt b.tt))
   (i1 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J6 j0 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c8 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n1 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[i,g,m1]
lemma Yo (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (J9 g m e (shiftRight e 5) pz k ws a b l (b4 f) n o (q8 f) (lor a.tt b.tt))
   (i1 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J9 j1 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c8 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n2 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (lor a.tt b.tt) ws<;>simp[j,i,m1]
lemma Q8 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K0 i l d (shiftRight d 5) ls pz f ws (q8 m) g n =
    (i5 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[k5,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e4,bd] using Yh i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e4,bd] using Yo i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K0
  change Bool.rec (motive:=fun _=>ac) (K0 i l d (shiftRight d 5) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;exact o a g q [] n
lemma Fb (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 r) i n =
    (i5 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F7 h o d (shiftRight d 5) e sz pz l ws g a b j (b4 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i1 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F7 j0 j1 k4 e4
  simp only[f3,g3,A4,k6,Y4,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold R8
  change Bool.rec (motive:=fun _=>ac) (R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[k5,e6,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma Z4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C2 i l e j ls pz d k ws o g=true ->
    (v5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C2 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold F6;simp only[Al,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A6 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t7 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m0,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c8 false g) (c8 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c8 false g) (c8 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b4 (a::g)=lor (b4 g) a.s0:=by
     change a.s0|||b4 g=b4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev I3 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M0 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev L9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev T2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (I3 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev T3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (O2 ls doAnd doOr a pre rest [] pre1 pre0) (O3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (I3 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev T4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (L9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A0 ls p u (f4 ws)=true ->
   (i5 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A0;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   I3 p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e8,e8,f3,f3,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O3 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A4] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   O2 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M0 ls u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L9 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   T2 p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   T3 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g3] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   T4 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g3] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g3] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q3 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i5 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A0 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A0;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I3 q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e8,e8,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O3 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O2 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M0 ls w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L9 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T2 q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T3 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T4 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g3]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i5,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma Q5 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fAnd a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fOr a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  v9 ls n o (f5 ck ws)=A0 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=I3 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,I3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=O3 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,O3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=O2 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,O2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=M0 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,M0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=L9 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,L9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=T2 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=T3 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=T4 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,T4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v9 A0;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B6 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d4) (tt:ℕ) :
  E8 j e d pz h ws a b i f k l g tt =
  o5 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E8 o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B7 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d4) (tt:ℕ) :
  F1 i k e d pz h ws a b j f l m g tt =
  o6 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold F1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma F3 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ) :
  An l e d pz h ws a ka b kb j f i k g tt =
  o5 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold An
 cases ka<;>cases kb
 . exact B6 ..
 . simp[Q6,o5,g3]
 . simp[Q6,o5,g3]
 . rfl
lemma F5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ) :
  At i m e d pz h ws a ka b kb k f j l g tt =
  o6 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold At
 cases ka<;>cases kb
 . exact B7 ..
 . simp[Q7,o6,g3]
 . simp[Q7,o6,g3]
 . rfl
lemma Er (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4) :
  Z1 g h e d ls pz f ws l1 =
  v9 ls (fun a _ b _=>E8 h e d pz f ws a b)
         (fun a _ b _=>F1 g h e d pz f ws a b) l1:=by
 unfold Z1 v9;rfl
lemma X4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d4} {tt:ℕ} :
  o5 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o5 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma X5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d4} {tt:ℕ} :
  o6 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o6 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
abbrev z7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c0 pre) (c0 mid)) (c0 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (Bool.rec (n1 tt ws) (n2 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aP (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G5 m j d (shiftRight d 5) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i1 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o5,o6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold K5 at h1 | unfold K8 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb
     first | unfold C0 at h2 | unfold C1 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) a g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) a g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb
     first | unfold C0 at h3 | unfold C1 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) b g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) b g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Z6 at h4 | unfold Z9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hc:=(P7 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(P7 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v9 ls fA fO (f5 ck' ws)=true ->
    (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[Q5 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact R2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G5
 cases n:beq (b4 ws) j
 . rw[u9];dsimp only;rw[Fi]
   cases ws.filter (fun w=>!m5 (xor j (0|||(0&&&f6 ws)|||d9 ws)) w) with
   | nil =>
    rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
     | cons u3 tl3 =>
      rw[Er];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact X4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact X5 h)
 . rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aO (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  L6 l j e (shiftRight e 5) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i5 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold L6
 cases beq (b4 ws) j
 . intro x
   rw[Q5 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>J3 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>J5 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine R2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[J3,J5] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j7] at hb m;rw[e8] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m0,m1,af,bq]
    first
    | (have hd:=P2 j (d8 e false a b) g i (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=P2 j (d8 e true a b) g i (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[S6];unfold Ag;refine R2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e8,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
      first
      | (have hd:=Q1 j (d8 e false a b) g i (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=Q1 j (d8 e true a b) g i (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aQ (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i5 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i1 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z7 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c0 i) (c0 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z7,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L8
 exact R2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z7,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z7,f3,↓reduceIte] using h))
lemma aA (f i m g e k2:ℕ) (p:ac×h7) :
  j8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v3 i p.2.ws||(p0 f g e (succ (succ k2)) p).any
    (fun q=>j8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j8 p0;simp only[s,ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[e8,S5,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Fb f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j8 p0;simp only[s,↓reduceIte,ai,ao,Q4];unfold S7;simp only[e8,S5,S6,Fh,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g7 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g7 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g7 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g7 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g7 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact aQ f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aP f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aO f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma X6 (f d g i e k2:ℕ) (ps:W (ac×h7))
  (k:ps.all (fun p=>!v3 d p.2.ws)=true)
  (j:(ps.flatMap (p0 f i e (succ (succ k2)))).all
   (fun q=>!j8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aA f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p0 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma P9 (g d f h e k2:ℕ) (rs:W h7)
  (j:rs.all (fun s=>!v3 d s.ws)=true)
  (i:(rs.flatMap (fun s=>p0 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=X6 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def q7 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def L1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:L1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  L1 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Zc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bA]
 . rw[ha.hhi,hb.hhi,aY]
 . refine ⟨t0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3,uP (h2 he).1,vP (h2 he).2,cm]
lemma bN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bK]
 . rw[ha.hhi,hb.hhi,bG]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5];rcases h2 he with h | h
   . rw[uP h,bl,z4 (by rw[bn,cm])]
   . rw[vP h,z4 (by rw[bn,cm])]
lemma bF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bB (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,aZ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t4,t1]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zn {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Fg (Y7 _) (n0 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Fg (Y7 _) (n0 hb).1;have x:a.c < 64^e.length:=(n0 ha).1;have hbc_lt:b.c < 64^e.length:=(n0 hb).1
 have j:=X7 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(S4 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t0 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 64^e.length:=t0 (t0 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Ze h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t0 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 64^e.length:=t0 (u5 ha.ha.1) (t0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zl h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,o9]
 . exact Xw h1 h2 h3 h4
 . exact Yi h1 h2 h3 h4
lemma aU (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bD (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F8 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aI (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:i9 (e7 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c8 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Wy (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (aU M e[r].1 e[r].2) (bD M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m6 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m6 (k w hw)] at j;simp[hr] at j
lemma Y1 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:i9 (e7 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c8 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wz (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma B8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 false ws=2^d.length - 1:=by
 have f:=o3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma X1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e7 M) (g2 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=cz.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases F8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases aI M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma El {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[K2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m5;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Ym,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w8 at n;split_ifs at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
       . rw[v6 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma X8 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i9 (e7 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B8 hp m j h (Nat.le_refl _) (by omega);refine El ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l9,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    X1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact El ws j R S hR hS n q
lemma Yn {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l9,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v6 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v6 e];simp[hi]
lemma Fa {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A7 (2^d.length - 1) (c8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l9,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v6 e,v6 f];simp[hi]
    . rw[v6 e,m9 f];simp[hi]
    . rw[m9 e,v6 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold A7;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Y2 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e7 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q0 j h;simp[v4,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e7,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[v4,e8,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q0 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v4,e8,hx,t]
lemma Ev {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e7 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x8 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Y2 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x8,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,e8,af,beq_eq] at zw;simp only[x8,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i2,
      za.toNat+o.toNat<=nb.toNat /\
      q5 (e7 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q5 (e7 M) (g2 M) o s1 z2 i2/\i2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i2,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i2,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i2,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e7,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e7,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x8,e8,af,beq_eq,h9,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true =>
       cases nb with
       | false=>simp at zh
       | true =>
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- Nat.xor_assoc] using this.symm
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e7,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x8,e8,af,beq_eq,h9,i7]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma Xo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e7 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+g8 ws l=32+u+k
lemma Xz {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q6 d e k nu2 pz ws) (hle:f<=nu2) :
  q6 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q6 avM_fn d k nu pz ws)
  (z0:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Eb f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ez r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K1 g (by omega) z)
 have hfc:=Xo z2 y hl;omega
lemma Xk {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:h7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,n9,i7,bk] using hc
lemma Xl {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:h7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact Xk l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,n9,i7,bk] using hc
lemma Ys {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:h7),
   c ∈ F6 i j g f sz ls pz ws a (lor d (c8 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n9,e6,i7,bk] using hc
lemma Fj {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Wx {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q6 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c7 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q6 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 64^e.length:=u5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t0 (t0 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t0 (u5 j.ha.1) (t0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,o9]
  . exact Yy h1 h2 h3 h4
  . exact Zd h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S4 h1 h2).1
 have zm:=X7 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l8 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Xh j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e7 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+c7 b.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c7 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Ep av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ek zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,En zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bo,bn,cm];exact f b p
         . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bn,cm];exact f a q
         . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Yx zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l8 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xd {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q6 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q6 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=n0 zd
 have e:=l8 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e7 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c7 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Eq (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ek t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Eo t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c7 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J8 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=l8 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma X9 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold F6 at h1
    cases hp':A6 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m0,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Al,g3,A4,k6,m3]
    have p:beq (lor (c8 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l9,m6 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c8 false f) (c8 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c8 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c8 false ws|||a.s1=((c8 false f|||c8 false m)|||a.a0)|||a.s0:=by
         rw[y,z5,Z2,n9,<- Zc o];apply aw;intro j;simp only[au,e6]
         cases (c8 false f).testBit j<;>cases (c8 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=lor (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma P3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l8 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=l8 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=l8 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Es {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,h9,o9,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 64^d.length:=Y7 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K4,J0 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Eh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,h9,r6,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 false (d8 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l9]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 false (d8 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l9,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Yv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R0 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr]
lemma Wr (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,Z8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m5 ((2^e.length - 1)^^^d9 ws) w=false) :
  l5 (2^e.length - 1) (d8 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R0 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e4 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e4 k l d) ws:=by
   rw[z];unfold e4;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e4 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e4 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[Wr] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J1 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Yw ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R0 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R0 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m5 (o^^^d9 g) w=false:=by
  unfold m5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m6 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[K2]
 have zf:g.all (m5 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma F0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e4 e f d:=by
 rw[g] at hw;unfold e4;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ec {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Xy {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e4 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ec g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ec g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Xx {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e4 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,F0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Za {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i5 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G5 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (d8 e m a b::a::e4 g i d)=true \/
    l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Es ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S3 q);have hδ_or:=Es ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S3 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i1 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases u:i1 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨u,?_⟩;simp only[o5,o6,ae,↓reduceIte];apply g0 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb
     first | unfold K5 | unfold K8
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d8] using zg))
     have xm:ck a=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zx;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) a g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) a g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d8] using zg))
     have xl:ck b=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zv;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) b g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) b g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(P7 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(P7 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (d8 e m a b::a::e4 g i d)=true \/
     l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i5 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v9 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[Q5 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact Q3 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G5 M k e (shiftRight e 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold G5
 cases zb:beq (b4 ws) k
 . rw[u9];simp only[Nat.zero_or,Nat.zero_and,r6];rw[Fi]
   cases hf:ws.filter (fun w=>!m5 (k^^^d9 ws) w) with
   | nil =>
    rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F5];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (d8 e m a b::a::e4 g i d)=true \/
        l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m5 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=F0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m5 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E5 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E5 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F3,B6];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F5,B7];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Xy ze o (fun w=>!m5 (k^^^d9 ws) w) hf xh;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F3,B6];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F5,B7];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Xx ze o (fun w=>!m5 (k^^^d9 ws) w) hf;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Er];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) v
 . rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Yz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i5 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   L6 M (2^n.length - 1) guard (shiftRight guard 5) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold L6
 cases z1:beq (b4 ws) l
 . rw[Q5 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>J3 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J5 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold J3 | unfold J5
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;apply g0 g;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=P2 l (d8 guard false a b) i j (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (d8 guard true a b) i j (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[S6];unfold Ag;refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=Q1 l (d8 guard false a b) i j (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=Q1 l (d8 guard true a b) i j (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn)
lemma Zb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i5 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   L8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c0 j) (c0 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z7 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases f:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨f,?_⟩;simp only[z7,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold L8
 exact Q3 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z7,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z7,f3,↓reduceIte] using hd⟩)
lemma Yu {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:h7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(p0 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w4];exact ble_eq.mpr t
 cases nb
 . unfold j8 p0;simp only[ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[g3,A4,S5,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=succ (k+2):=by
          rw[w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Fb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j8 p0;simp only[↓reduceIte,ai,ao,Q4];unfold S7;simp only[g3,A4,S5,S6,Fh,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w4] at s
       cases j:beq (g7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at i;cases i
           have x:succ (g7 st0.ws) < succ (k+2):=by rw[w4];omega
           rcases d with hb | hu
           . left;exact Zb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact Za (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact Yz (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Zq {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d6 M n f w)
  (xx:q6 xh f (k+3) nb.toNat pz ws)
  (ue:n3 (e7 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:h7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i5 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i5 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v5 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q6 xh f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e7 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n8 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q0 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (u6 f.length pz xx.1).mp (E9 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e7 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=X8 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B8 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n8 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e7 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q6 xh f (k+2) nu_out c.pz c.ws /\
        n3 (e7 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n8 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d6 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i1 ls a.tt b.tt z=true:=bC ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n4 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bE zg xc
      . subst zw;exact bN zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Wx (nw:=nw) e zg xc zw rfl hz' ze (Xz xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q6 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E9 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have yq:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=n0 zg;have xq:=n0 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l8 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l8 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c8 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,z5,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k4
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i7,<- zw] using un
      have hfr':(if e then n2 M z ws else n1 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xc uq
       . exact Xj uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zn vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then ye else yr) =
        e6 d nw|||c8 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=n4 f.length:=Ya f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c8 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,h9,i7,r6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c8 d r) z0=true:=by simpa[beq_eq,n9] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Yn hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Xl l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<- xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:c8 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Y1 hp yb uz
         | true=>simp at hnb0
       . exact B8 hp yf yb uz va (beq_eq.mp xz)
      have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Xf zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c8 false m=z0:=fun m _ u zh =>
       Y1 hp u (zh ▸ n8 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n8 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A6 ls a.tt z=true:=aM ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a uj;have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst xw;exact bF (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Xd (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=E9 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have yq:=(u6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n0 zg
        have ub:=l8 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c8 false m=z0:=Y1 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c8 false l0)) (c8 false t)=c8 false r:=by
      simp[r,z5]
     have vk:⟨z,zi,m⟩ ∈ F6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 false l0)) r t:=by
      unfold F6;have hpor':A6 ls a.tt (xor M a.tt)=true:=by simpa[r6,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t7 M (xor M a.tt) ws=true:=by simpa[r6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c8 false l0)) (c8 false t)) a.a0 =
        e6 false nw|||c8 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e6 false nw|||c8 false r) z0=true:=by simpa[beq_eq,n9] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c8 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,n9,n9];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c8 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c8 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c8 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Ys l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ey {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q0 e d
  cases nb<;>simp[j8,v8,Fo,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j8 v8;simp only[ae,↓reduceIte];exact Y2 e (n8 d) f
   . unfold j8 v8;simp only[↓reduceIte];exact Y2 e (n8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j8 v8;simp only[ae,↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
    . unfold j8 v8;simp only[↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o3 (n8 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (u6 lanes.length pz j.1).mp (E9 t e m j (n8 d) f)
    apply Yu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fo,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zq hp t e m j d f hg;unfold p0;simp only[w4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x5 tt rest
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x6 tt rest
lemma Xr (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e)/64 =
       x5 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Xs (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e)/64 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma K7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c7 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,S0],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=X7 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+f7 e) l=c7 w.c l+g8 e l /\
   c7 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c6:ℕ:=68719476735
def g4:ℕ:=19023446394
lemma aJ:c6=2^i8 - 1:=by decide +kernel
lemma z6 (r:ℕ):c6.testBit r=decide (r < i8):=by
 rw[aJ,ax]
def Fu:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cP (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x9:W (W ac):=Fu.map cP
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Df (M:ℕ):ad ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (Df M)
def G2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x5 w.tt d)&&beq w.b (x6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def I2 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x5 w d
 let b:=x6 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma R9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G2 M e d w=true):d6 M e d w:=by
 unfold G2 at h;simp only[ah,cj,beq_eq,h9,i7,r6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Xr w.tt d
 . rw[hb];exact Xs w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w6 (J.map fun w=>w.getD i false)
lemma Zh (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v7 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Aa,Zh]
lemma Af {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ae {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Zj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Zi {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fm (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Am {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v7,v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Zj (by rw[hl _ (Af h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ae (cy h)]
lemma Zs {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v7,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Af h)];exact hi)
 . rw[Ae (cy h)];rfl
lemma aT {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=false:=by
 rw[v7,Ae (by omega)];rfl
lemma Fs {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&c6=x:=by
 apply aw;intro r;rw[ar,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Fv {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||c6=c6:=by
 apply aw;intro r;rw[au,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Aq (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x7 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Zi (w:=J.getD r []) (g:=g);rw[hl _ (Af h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fx:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w3 (gs:W Gate):ℕ:=(gs.filter fun g=>Fx g.op).length
lemma Wu (C:Circuit):w3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Zu {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j9 c6 av (g5 J i))
  (g:Gate) (hg:Aq g) :
  ∃ z,(j9 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c6 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aT hN;have m:∀ r,i8<=r->c6.testBit r=false:=fun r hr=>by rw[z6];simp;omega
 have hmk':∀ r,r < i8->c6.testBit r=true:=fun r hr=>by rw[z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fs (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fs (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fv (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fv (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def L2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma aB (gs:W Gate) :
  ∀ J,L2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[L2]
 | cons g gs ih=>intro J;show L2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aC (gs:W Gate) (hg:∀ g ∈ gs,Aq g)
  (m:g4≠0) (l:g4≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j9 c6 av (g5 J i))->∀ o,g5 (L2 gs J) o=g4 ->
   k7 (e7 c6) (g2 c6) g4 gs.length (w3 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Zu hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:w3 gs<=w3 (g::gs):=by
   unfold w3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c6 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Am hl g hi];exact d i
    exact inl (B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w3 (g::gs)=w3 gs+1:=by
     unfold w3;rw[List.filter_cons,ite_eq_left (by simp[Fx,j])];simp
    have h:w3 (g::gs) - 1=w3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bO:x9.length=i8:=by decide +kernel
lemma Fw:∀ w ∈ x9,w.length=12:=by decide +kernel
lemma J4:g4≠0/\g4≠c6/\g4&&&c6=g4:=by decide +kernel
lemma aX:(List.range 12).all (fun i =>
 let x:=g5 x9 i
 beq x 0||beq x c6||(a6.map (fun u=>land u c6)).contains x)=true:=by decide +kernel
lemma aW:w6 (Fu.map (fun p=>(19023446394:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def R5 (i j w:Nat):Nat:=P0 (Nat.pow 2 i) fun pi=>P0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1u (i j w:Nat):R5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold R5;rw[Av,Av,T1,T1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ye (i j w k:Nat) :
  (R5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1u]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m7:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>R5 i j (m7 xs w)
def Z3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Z3 xs)
lemma J2 (xs:W (Nat×Nat)) (w k:Nat) :
  (m7 xs w).testBit k=w.testBit (Z3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ye i j _ k).trans (ih _)
lemma Yc (xs:W (Nat×Nat)):Function.Injective (m7 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Z3 xs).surjective k;simpa only[J2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Yb (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a&&&b)=m7 xs a&&&m7 xs b:=by
 apply aw;intro j;simp only[J2,ar]
lemma Yk (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a|||b)=m7 xs a|||m7 xs b:=by
 apply aw;intro j;simp only[J2,au]
lemma Yd (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a^^^b)=m7 xs a^^^m7 xs b:=by
 apply aw;intro j;simp only[J2,ay]
lemma Xt (xs:W (Nat×Nat)):m7 xs 0=0:=by
 apply aw;intro j;simp[J2]
lemma Xg (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e7 m) (g2 m) g k nu s ->
  k7 (e7 (m7 xs m)) (g2 (m7 xs m))
   (m7 xs g) k nu (s.image (m7 xs)):=by
 let f:=m7 xs;have fi:Function.Injective f:=Yc xs;have z0:f 0=0:=Xt xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Yb xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Yk xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Yd xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (l6 M A)
def A3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A3 xs (am/2) else A3 xs (am/2)
def B (am:ℕ):W ℕ:=A3 a6 am
lemma Xv {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma Ew {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma aG {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Eg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (F2 hb (aG h))
lemma Xm {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Eg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R4 (L:W ℕ):∀ (am a:ℕ),a ∈ A3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Ww (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k :=
 Eg (fun a ha=>R4 a6 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e7 M) (g2 M) (g4&&&M) 1 0 zs S
lemma X0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Yj hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Yt (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def L4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def j4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t8 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (I2 e f)
def x4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:b5 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold j2 at hb;unfold b5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Yp (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x4 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G2 M (t8 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fl:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[v0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v0,ite_eq_right hc,ih,aN,aN];tauto
lemma Yq:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cO (d e:W (ℕ×ℕ)) (w:ℕ):(I2 d e w).tt=w:=rfl
lemma Zz (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I2 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cO]
lemma Fp (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j4 M d e A).map J.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Zz _ _ _
lemma Zt {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  G2 M d e (I2 d e y)=true:=by
 unfold G2 I2;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fn {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ j4 M d e A) :
  ∃ x ∈ A,w=I2 (t8 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fl _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  x4 M d f j g i K e (j4 M d e A) A=true:=by
 rw[Yp,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fp];exact Yq _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fn hw;exact Zt (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j4 M d e A).map J.tt).contains (land x M))=true
   rw[Fp]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fl _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fn hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aH ha hl
lemma Xa {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (K1 hb d (le_refl 1))
lemma Xu {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Wp {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (F2 (K1 (Ed (n8 d)) f (le_refl 1)) hS)
lemma Fk {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x4 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x4 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t8 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z5 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  R9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n8 hpor'
 have zt:l.length<=K+1:=by
  have:=o3 htr';rw[bR za,cb] at this;omega
 have xn:=Q2 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K7 j (by omega)
 have zb:=l8 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q6 (fun M'=>l6 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l6 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact E9 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E7 v j htr';rw[hl,z9] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Y5,K6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:q7 zv m o K l=true:=by
  unfold q7;simp only[yh,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E7 v j htr'
    . simp only[ai];exact B8 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact X8 v za j htr' t h
    . rfl
 have zw:L4 M zu l=true:=by
  simp only[L4,bt,h9,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma a8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Xm h h'
lemma a5 (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k:=Ww am h
lemma Dw {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Xa d h
lemma c9 {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma e0 {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Yt w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Xu e h
lemma k9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Wp d h
lemma g6 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=X0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def S8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ea {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ S8 M A<->x ∈ l6 M A:=by
 simp only[S8,l6,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m7 xs M) M'&&beq (m7 xs (land g4 M)) (land g4 M')&&(S8 M A).all (fun x=>(S8 M' A').contains (m7 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Xg xs M (g4&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply F2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ea.mp (e x (Ea.mpr hx))
def F4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W h7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W h7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (c8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W h7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W h7)
       (Bool.rec (motive:=fun _=>W h7) []
        (F4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W h7) []
       (P0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W h7) []
         (P0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W h7) []
           (F4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W h7:=F4 h e K g M d (G3 true d) 0 f 0 []
lemma Zr (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma aD {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma X2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=false:=by
 rw[l9];simp only[List.any_eq_false];intro w hw;have h1:=aD (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Ee {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:c8 false ws=2^d.length - 1) :
  c8 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l9,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l9,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[X2 g r i,ax];simp[hr]
lemma Dy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c8 true (l1++l2)=2^d.length - 1) :
  lor (c8 true l1) (c8 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 true l1)|||(c8 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z5,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l9,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 true ws).testBit r=true:=by
      rw[l9,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[X2 h r j,X2 g r j,ax];simp[hr]
lemma Xq {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=Q2 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K7 n (by omega);have j:=K7 m (by simp at t;omega)
 have i:=l8 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l8 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   L4 M zb (d.reverse++l2)=true ->
   q7 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:h7) ∈
    F4 (2^e.length - 1) (f8 lanes.length) K zb M ws (G3 true ws)
     d.length (l4 K lanes - f7 d.reverse) (c8 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold q7 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee o hnc
  unfold F4
  have zi:(!d.isEmpty&&beq (c8 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>W h7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold q7 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c8 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee zm hnc
  rw[Zp true (w::ws)];unfold F4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c8 true d.reverse) (c8 true ws)=2^e.length - 1 :=
    Dy hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d6 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,Zr];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Xq zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 true d.reverse) w.s1=c8 true (w::d).reverse:=by
    rw[be,z5];change (c8 true d.reverse)|||w.s1=(c8 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 true (w::d).reverse) (c8 true ws)=2^e.length - 1:=by
    apply Dy hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Av,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Yl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x4 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(r5 zf k g K zr M m).all
   (fun s=>!j8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x4 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t8 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Z5 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>R9 (zd w hw);apply Fk zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:h7) ∈ r5 zf k g K zr M m:=by
  unfold r5;rw[zi,r,t]
  have h1:=Dz xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c8] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o3 htr';rw[bR zj,cb] at this;omega
 have x1:=Q2 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K7 zg (by omega)
 have y:=l8 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q6 (fun M'=>l6 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l6 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun M'=>l6 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K k M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Yl (R1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 X0 (b9 k hL i)
lemma x3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,d5 p.1 (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e a6)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  d5 M K :=
 Ew (d7 k (fun p hp=>Xv (hL p hp)) i)
lemma Em {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W J}
  (hI:j=j4 M d e A)
  (m:d0 M d g k f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 k f h K l M j).all
   (fun s=>!j8 M d g k f K true s.ls s.pz s.ws)=true) :
  U M A K l:=by
 subst hI;exact b9 m hL i
abbrev y0 (cell target ngoal m60 guard k:ℕ) (s:h7):ac :=
 !j8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev G1 (cell target ngoal m60 guard k:ℕ) (q:ac×h7):ac :=
 !j8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (r5 M60 GD BI K req M (j4 M T L A)).all (y0 M T NG M60 GD K)
section Cert
abbrev SF (M a K:ℕ):=V M (B a) K
abbrev RF (M a K:ℕ) (r:List ℕ):=U M (B a) K r
lemma pS {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K [] M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):V M (B a) K:=@d7 M t n m g b K ln (B a) hc hl hr
lemma pR {M a K:ℕ} {req:List ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K req M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):U M (B a) K req:=@b9 M t n m g b K ln (B a) req hc hl hr
lemma pSL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K [] M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):V M (B a) K:=g6 (Em hI hc hl hr)
lemma pRL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {req:List ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K req M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):U M (B a) K req:=Em hI hc hl hr
lemma tZ {M M' a a' K:ℕ} (xs:List (ℕ×ℕ)) (h:V M' (B a') K) (hc:X xs M M' (B a) (B a')=true:=by decide +kernel):V M (B a) K:=Z hc h
lemma sM {M K a':ℕ} (a:ℕ) (h:V M (B a') K) (hc:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel):V M (B a) K:=a8 hc h
lemma sW {M a' k1 k2:ℕ} (a:ℕ) (h:V M (B a') k2) (hA:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel) (hk:Nat.ble k1 k2=true:=by decide +kernel):V M (B a) k1:=Dw (Nat.ble_eq.mp hk) (a8 hA h)
lemma rSp {M K a:ℕ} {req:List ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K (w::req)) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):U M (B a) K req:=c5 w hA (k9 req h1) h2
lemma sSp {M K a:ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K [w]) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):V M (B a) K:=g6 (c5 w hA (k9 [] h1) h2)
abbrev u_0:=59993193975
abbrev u_1:=0x7ffffffffffffffffffffffff
abbrev u_2:=1056964608
abbrev u_3:=2181570690
abbrev u_4:=59993190455
abbrev u_5:=16515072
abbrev u_6:=0xfffffffffffffffffffffffff
abbrev u_7:=0xfffffffffffffffffffffffffffffffffffffff
abbrev u_8:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev u_9:=0x7fffffffffffffff
abbrev u_10:=1090785345
abbrev u_11:=67645734912
abbrev u_12:=258048
abbrev u_13:=18887098738
abbrev u_14:=41106095237
abbrev u_15:=72057594037927935
abbrev u_16:=59993193920
abbrev u_17:=34359738367
abbrev u_18:=4363141380
abbrev u_19:=17452565520
abbrev u_20:=0x20820820820820820820820
abbrev u_21:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev u_22:=68719476735
abbrev u_23:=0xffffffffffffffff
abbrev u_24:=18887098688
abbrev u_25:=18887098418
abbrev u_26:=1048575
abbrev u_27:=59993190400
abbrev u_28:=59070443575
abbrev u_29:=52613550129
abbrev u_30:=59992965120
abbrev u_31:=59056029175
abbrev u_32:=34905131040
abbrev u_33:=35433480225
abbrev u_34:=33554431
abbrev u_35:=41106092037
abbrev u_36:=56922430784
abbrev u_37:=59070447095
abbrev u_38:=59070447040
abbrev u_39:=59978547200
abbrev u_40:=59992968695
abbrev u_41:=51539804160
abbrev u_42:=57811623232
abbrev u_43:=56908320117
abbrev u_44:=55629840435
abbrev u_45:=55629843699
abbrev u_46:=0x20820
abbrev u_47:=0x20820820
abbrev u_48:=9439488
abbrev u_49:=41106095232
abbrev u_50:=39738149184
abbrev u_51:=9853248
abbrev u_52:=937393655
abbrev u_53:=18266341696
abbrev u_54:=52344913920
abbrev u_55:=39728449893
abbrev u_56:=55834787892
abbrev u_57:=8652864
abbrev u_58:=37590138915
abbrev u_59:=0xffffffffffffffffffffffff
abbrev u_60:=59056025655
abbrev u_61:=18887098368
abbrev u_62:=37581107235
abbrev u_63:=18253758834
abbrev u_64:=903306560
abbrev u_65:=14417920
abbrev u_66:=922746880
abbrev u_67:=0x20820820820820820820820820820
abbrev u_68:=35433615360
abbrev u_69:=55848422656
abbrev u_70:=53448478720
abbrev u_71:=57811406144
abbrev u_72:=18266341426
abbrev u_73:=55616471091
abbrev u_74:=38168166435
abbrev u_75:=59992965175
abbrev u_76:=41876090919
abbrev u_77:=18266341746
abbrev u_78:=41106092032
abbrev u_79:=0x4805025845c5
abbrev u_80:=56720624896
abbrev u_81:=834931776
abbrev u_82:=18886950912
abbrev u_83:=41106014208
abbrev u_84:=58902183990
abbrev u_85:=869007411
abbrev u_86:=53448281152
abbrev u_87:=869007360
abbrev u_88:=920128950
abbrev u_89:=18014398509481983
abbrev u_90:=40804102149
abbrev u_91:=59055800320
abbrev u_92:=42530404839
abbrev u_93:=664697319
abbrev u_94:=52613553216
abbrev u_95:=40804105349
abbrev u_96:=57811402752
abbrev u_97:=56922427392
abbrev u_98:=869010624
abbrev u_99:=869010675
abbrev u_100:=55848209664
abbrev u_101:=23622410262
abbrev u_102:=57811619840
abbrev u_103:=59978772535
abbrev u_104:=18886951282
abbrev u_105:=41106017413
abbrev u_106:=59992968640
abbrev u_107:=18886951232
abbrev u_108:=38924524544
abbrev u_109:=18874368000
abbrev u_110:=41104179200
abbrev u_111:=59070218240
abbrev u_112:=40802270341
abbrev u_113:=53435436096
abbrev u_114:=53448481856
abbrev u_115:=0x820820820820820820820
abbrev u_116:=18819842162
abbrev u_117:=42540468711
abbrev u_118:=53435633713
abbrev u_119:=59070443520
abbrev u_120:=59978547255
abbrev u_121:=40804105344
abbrev u_122:=54761041920
abbrev u_123:=55630049331
abbrev u_124:=59070218295
abbrev u_125:=0x20820820820820820
abbrev u_126:=1152921504606846975
abbrev u_127:=36810001537
abbrev u_128:=58902187446
abbrev u_129:=42530245095
abbrev u_130:=42540466215
abbrev u_131:=0x820820820820820820820820
abbrev u_132:=21474837760
abbrev u_133:=0x820820820820
abbrev u_134:=0x820820820820820820820820820
abbrev u_135:=0x20820820820820820820820820
abbrev u_136:=0x820820820820820820820820820820820820820
abbrev u_137:=0x20820820820820820820820820820820820820
abbrev u_138:=0x20820820820820820820820820820820820
set_option maxHeartbeats 0 in
lemma s10:SF 53435433009 2046 7:=pS 18807259184 34628173825 262143 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s11:SF 56706990132 2046 6:=pS 17783849008 38923141124 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s12:SF u_33 2046 3:=pS 1073741856 34359738369 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s13:SF 57797509173 2046 9:=pS 18874368048 38923141125 u_17 u_46 0x258a1 [(53435433009,8),(56706990132,7),(u_33,4)] (I s10 (I s11 (I s12 a3)))
set_option maxHeartbeats 0 in
lemma s14:SF 587202595 2046 4:=pS 553648162 33554433 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s15:SF u_73 2046 9:=pS 18807259186 36809211905 u_17 u_46 0x24961 [(53435433009,8),(u_33,4),(587202595,5)] (I s10 (I s12 (I s14 a3)))
set_option maxHeartbeats 0 in
lemma s16:SF 654471207 2046 8:=pS 620904482 33566725 u_17 0x20 0x23 [(587202595,5)] (I s14 a3)
set_option maxHeartbeats 0 in
lemma s17:SF u_74 2046 6:=pS 1627389986 36540776449 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s18:SF 42530242599 2046 8:=pS 1694498850 40835743749 u_22 0x820 0x8e1 [(u_74,7),(587202595,5)] (I s17 (I s14 a3))
lemma s19:SF 155686 2046 4:=tZ (Y 0x8064d60e75134e) s14
set_option maxHeartbeats 0 in
lemma s20:SF 42530402343 2046 10:=pS 1694646306 40835756037 u_23 u_47 0x259a3861 [(654471207,9),(42530242599,9),(u_74,7),(u_33,4),(155686,5)] (I s16 (I s18 (I s17 (I s12 (I s19 a3)))))
lemma s21:SF 889409589 2046 8:=tZ (Y 0x10140d719) s16
lemma s22:SF u_29 2046 6:=tZ (Y 0x8c01017417cc650051318898) s17
set_option maxHeartbeats 0 in
lemma s23:SF 56908533813 2046 8:=pS 18253758512 38654775301 u_22 0x20 0x21 [(u_29,7)] (I s22 a3)
lemma s24:SF u_56 2046 6:=tZ (Y 0x68e710751) s11
lemma s25:SF 213044 2046 4:=tZ (Y 0x8010160e650751) s14
set_option maxHeartbeats 0 in
lemma s26:SF u_103 2046 12:=pS 18874515506 41104257029 u_6 0x820820820820820820 0x9e79e89659638e18a2 [(57797509173,10),(u_73,10),(42530402343,11),(889409589,9),(56908533813,9),(56706990132,7),(u_29,7),(u_56,7),(u_33,4),(587202595,5),(213044,5),(155686,5)] (I s13 (I s15 (I s20 (I s21 (I s23 (I s11 (I s22 (I s24 (I s12 (I s14 (I s25 (I s19 a3))))))))))))
set_option maxHeartbeats 0 in
lemma s27:SF 14417975 2038 13:=pS 12582962 1835013 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s28:SF u_124 2038 13:=pS 18266193970 40804024325 u_15 0x20 0x1f [(14417975,14)] (I s27 a3)
set_option maxHeartbeats 0 in
lemma s29:SF u_75 2038 13:=pS 18886950962 41106014213 u_6 0x20 0x1f [(u_124,14)] (I s28 a3)
set_option maxHeartbeats 0 in
lemma s30:SF u_4 2038 13:=pS u_25 u_35 u_7 0x20 0x1f [(u_75,14)] (I s29 a3)
set_option maxHeartbeats 0 in
lemma q31:RF u_4 2046 13 [u_5]:=pR u_25 u_35 u_7 0x20 0x20 [(u_103,13)] (I s26 a3)
lemma s32:SF u_4 2046 13:=sSp u_5 2038 s30 q31
set_option maxHeartbeats 0 in
lemma s33:SF 3575 2044 14:=pS 370 3205 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s34:SF 59055803895 2044 14:=pS 18253611378 40802192517 u_15 0x20 0x1f [(3575,15)] (I s33 a3)
set_option maxHeartbeats 0 in
lemma s35:SF 59978550775 2044 14:=pS 18874368370 41104182405 u_6 0x20 0x1f [(59055803895,15)] (I s34 a3)
set_option maxHeartbeats 0 in
lemma s36:SF u_40 2044 14:=pS u_104 u_105 u_7 0x20 0x1f [(59978550775,15)] (I s35 a3)
set_option maxHeartbeats 0 in
lemma s37:SF u_0 2044 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_40,15)] (I s36 a3)
set_option maxHeartbeats 0 in
lemma q38:RF u_0 2046 14 [4032]:=pR u_13 u_14 u_8 0x20 0x20 [(u_4,14)] (I s32 a3)
lemma s39:SF u_0 2046 14:=sSp 4032 2044 s37 q38
set_option maxHeartbeats 0 in
lemma s40:SF 153957 2045 7:=pS 147808 6149 u_26 0 0 [] a3
lemma s41:SF u_51 2045 7:=tZ (Y 0x4805025c5) s40
set_option maxHeartbeats 0 in
lemma s42:SF 10119590 2045 8:=pS 8536354 1583236 u_22 0 0 [] a3
lemma s43:SF 587348195 2045 8:=tZ (Y 0x8020650c4cd30e5d160d64e75138d) s42
lemma s44:SF 647498150 2045 8:=tZ (Y 0x64d68e751) s42
lemma s45:SF 596379875 2045 8:=tZ (Y 0x8020648d60e65150d74d351) s42
set_option maxHeartbeats 0 in
lemma s46:SF 9177315 2045 6:=pS 8388706 788609 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s47:SF u_57 2045 3:=pS 8388672 264192 15 0 0 [] a3
lemma s48:SF u_48 2045 3:=tZ (Y 0x206512) s47
lemma s49:SF 2340 2045 3:=tZ (Y 0x4825c5086188148) s47
lemma s50:SF 137280 2045 3:=tZ (Y 0x48c5d1) s47
abbrev L51:List (ℕ×ℕ):=[(153957,8),(u_51,8),(10119590,9),(587348195,9),(647498150,9),(596379875,9),(9177315,7),(u_57,4),(u_48,4),(2340,4),(137280,4)]
def I51:List J:=[⟨39,0x1ffc0000001ff,0x3020860c10420002200442c3,0x1ffc00000013c,0x3020860c1043ffc22004433c,0x3020860c1042000220044200,0x1001040000000040,0,0x1001040000000040,0x40001041041001⟩,⟨159744,0x1fff000000001fc0000,0x1830430000184188041981008,0x1fff000000000640000,0x1830431fff184188040641008,0x1830430000184188040001008,0x41041041000000,0,0x41041041000000,0x1000000000041041⟩,⟨10223616,0x7e00000000001e000000,0xe0c1800e18618e3049c222010,0x7e000000000002000000,0xe0c187ee18618e30482222010,0xe0c1800e18618e30480222010,0x1040000000040001,0,0x1040000000040001,0x1041041001040⟩,⟨654311424,0xfffff80000000003fe0000000,0x41020821002900000020,0xfffff800000000016e0000000,0xfffffc10208210016e0000020,0x41020821000000000020,0x1041041000001041,0,0x1041041000001041,0x41040000⟩,⟨17043521,0x1f8000003e0001e0003e00,0x29520122492c02980e4883241,0x1f8000003e000100000c00,0x2953f922492fe298104880c41,0x29520122492c0298004880041,0x41000001001000,0,0x41000001001000,0x1000041040040041⟩,⟨34087042,0x3c00000003f,0x54a4d69532d2d54290910843c,0x3c000000003,0x54a4d69532d2d57e909108403,0x54a4d69532d2d542909108400,0x1041040000000041,0,0x1041040000000041,0x1041041000⟩,⟨68174084,0xfe00003ffc0000e003fc000,0x8201084880012820610264082,0xfe00003ffc0000800198000,0x82ff0848bffd2820810198082,0x8201084880012820010000082,0x1000041040040000,0,0x1000041040040000,0x41000001001041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI51:I51=j4 u_93 629293410 L51 (B 2045):=by rfl
abbrev f51 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_93 629293410 35403909 u_6 u_125 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r51:List h7:=r5 u_6 u_125 0x28a28a258e38e3924 12 [] u_93 I51
lemma c51:d0 u_93 629293410 35403909 u_6 u_125 0x28a28a258e38e3924 12 L51=true:=by decide +kernel
abbrev o51k:List (Bool×h7):=(r51).flatMap (fun s=>p0 u_93 u_6 u_125 11 (true,s))
set_option maxHeartbeats 0 in
lemma o51s_0:((o51k).take 3).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_1:(((o51k).drop 3).take 1).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_2:(((o51k).drop 4).take 1).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_3:(((o51k).drop 5).take 3).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_4:(((o51k).drop 8).take 4).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_5:(((o51k).drop 12).take 7).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_6:(((o51k).drop 19).take 17).all (f51 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o51s_d7:((o51k).drop 36).all (f51 11)=true:=by decide +kernel
lemma o51s:(o51k).all (f51 11)=true:=I9 o51s_0 (n7 o51s_1 (n7 o51s_2 (n7 o51s_3 (n7 o51s_4 (n7 o51s_5 (n7 o51s_6 o51s_d7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o51:(r51).all (fun s=>!j8 u_93 629293410 35403909 u_6 u_125 12 true s.ls s.pz s.ws)=true:=P9 u_93 629293410 35403909 u_6 u_125 9 r51 (by decide +kernel) o51s
lemma s51:SF u_93 2045 12:=pSL hI51 c51 (I s40 (I s41 (I s42 (I s43 (I s44 (I s45 (I s46 (I s47 (I s48 (I s49 (I s50 a3))))))))))) o51
set_option maxHeartbeats 0 in
lemma s52:SF 937164800 1023 13:=pS 633339904 303824896 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s53:SF 937390080 1023 13:=pS 633487360 303902720 u_15 0x20 0x1f [(937164800,14)] (I s52 a3)
set_option maxHeartbeats 0 in
lemma s54:SF 937393600 1021 13:=pS 633487680 303905920 u_1 0x20 0x1f [(937390080,14)] (I (sM 1021 s53) a3)
set_option maxHeartbeats 0 in
lemma s55:SF u_52 1021 13:=pS 633487730 303905925 u_7 0x20 0x1f [(937393600,14)] (I s54 a3)
set_option maxHeartbeats 0 in
lemma q56:RF u_52 2045 13 [u_19]:=pR 633487730 303905925 u_7 0x20 0x20 [(u_93,13)] (I s51 a3)
lemma s57:SF u_52 2045 13:=sSp u_19 1021 s55 q56
set_option maxHeartbeats 0 in
lemma s58:SF 59055803840 2013 14:=pS 18253611328 40802192512 16777215 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s59:SF 59978550720 2013 14:=pS 18874368320 41104182400 u_15 0x20 0x1f [(59055803840,15)] (I s58 a3)
set_option maxHeartbeats 0 in
lemma s60:SF u_106 2013 14:=pS u_107 41106017408 u_1 0x20 0x1f [(59978550720,15)] (I s59 a3)
set_option maxHeartbeats 0 in
lemma s61:SF u_16 2013 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_106,15)] (I s60 a3)
set_option maxHeartbeats 0 in
lemma s62:SF u_0 2013 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s61 a3)
set_option maxHeartbeats 0 in
lemma q63:RF u_0 2045 14 [u_11]:=pR u_13 u_14 u_8 0x20 0x20 [(u_52,14)] (I s57 a3)
lemma s64:SF u_0 2045 14:=sSp u_11 2013 s62 q63
set_option maxHeartbeats 0 in
lemma s65:SF 54761041971 2043 8:=pS 18253742130 36507299841 u_22 0 0 [] a3
lemma s66:SF 57982279734 2043 8:=tZ (Y 0x10068164260074508d04e01015135039089e81f) s18
lemma s67:SF u_56 2043 6:=tZ (Y 0x8010164060174504e01015181e89f7de) s17
set_option maxHeartbeats 0 in
lemma s68:SF u_29 2043 6:=pS 18253742128 34359808001 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s69:SF u_76 2043 7:=pS 1073889314 40802201605 u_17 0 0 [] a3
lemma s70:SF u_68 2043 3:=tZ (Y 0x300445) s12
lemma s71:SF u_41 2043 3:=tZ (Y 0x40044589e) s12
set_option maxHeartbeats 0 in
lemma s72:SF u_60 2043 10:=pS 18253758514 40802267141 u_15 0x20820820820 0x269a28e3861 [(54761041971,9),(57982279734,9),(u_56,7),(u_29,7),(u_76,8),(u_68,4),(u_41,4)] (I s65 (I s66 (I s67 (I s68 (I s69 (I s70 (I s71 a3)))))))
lemma s73:SF 14377014 2043 8:=tZ (Y 0x10060164268074540c00d04e08c1513133543964574d6516) s16
lemma s74:SF 158118 2043 6:=tZ (Y 0x6817020447458078888cb08d10e1511ce20d2d134e) s11
lemma s75:SF 216372 2043 6:=tZ (Y 0x70268474588880a8cb10e09015120e2902d1390) s11
lemma s76:SF 13847808 2043 6:=tZ (Y 0x2022842c58828048c510e090151714696757396414457516) s11
lemma s77:SF 155686 2043 4:=tZ (Y 0x8060164074500d04e15134e) s14
lemma s78:SF 9586944 2043 4:=tZ (Y 0x2002c1385600001745151654057457) s14
lemma s79:SF 213044 2043 4:=tZ (Y 0x8010164060174504e010151) s14
set_option maxHeartbeats 0 in
lemma s80:SF 14380470 2043 10:=pS 12730674 1649796 u_23 0x20820820820 0x259658e38e1 [(14377014,9),(158118,7),(216372,7),(13847808,7),(155686,5),(9586944,5),(213044,5)] (I s73 (I s74 (I s75 (I s76 (I s77 (I s78 (I s79 a3)))))))
set_option maxHeartbeats 0 in
lemma s81:SF u_94 2043 7:=pS 18253742144 34359811072 u_26 0 0 [] a3
lemma s82:SF 14114112 2043 8:=tZ (Y 0x1802022842c57808828048c500c10e090151312414396457516) s23
lemma s83:SF u_69 2043 8:=tZ (Y 0x2002822c450538080208458c4408d014040088c1175de31e) s23
set_option maxHeartbeats 0 in
lemma s84:SF u_36 2043 10:=pS u_53 38656089088 u_23 u_46 0x21862 [(u_94,8),(14114112,9),(u_69,9)] (I s81 (I s82 (I s83 a3)))
lemma s85:SF 220533 2043 8:=tZ (Y 0x30040238444578688880a8cb20a) s23
lemma s86:SF 162279 2043 8:=tZ (Y 0x3003814020444457868078888cb08d18d1cd20d2cd) s23
lemma s87:SF u_51 2043 6:=tZ (Y 0x1802012c57806010058cc74e1517d2654057317394454494) s17
set_option maxHeartbeats 0 in
lemma s88:SF u_37 2043 13:=pS u_77 u_95 u_21 u_133 0x9a69249628a2 [(u_60,11),(14380470,11),(u_36,11),(u_94,8),(220533,9),(162279,9),(u_51,7),(u_29,7)] (I s72 (I s80 (I s84 (I s81 (I s85 (I s86 (I s87 (I s68 a3))))))))
set_option maxHeartbeats 0 in
lemma s89:SF 922972160 2027 14:=pS 620904448 302067712 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s90:SF 59978772480 2027 14:=pS 18874515456 41104257024 u_15 0x20 0x1f [(922972160,15)] (I s89 a3)
set_option maxHeartbeats 0 in
lemma s91:SF u_27 2027 14:=pS u_61 u_78 u_1 0x20 0x1f [(59978772480,15)] (I s90 a3)
set_option maxHeartbeats 0 in
lemma s92:SF u_16 2027 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,15)] (I s91 a3)
set_option maxHeartbeats 0 in
lemma s93:SF u_0 2027 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s92 a3)
set_option maxHeartbeats 0 in
lemma q94:RF u_0 2043 14 [u_2]:=pR u_13 u_14 u_8 0x20 0x20 [(u_37,14)] (I s88 a3)
lemma s95:SF u_0 2043 14:=sSp u_2 2027 s93 q94
lemma s96:SF u_96 2039 9:=tZ (Y u_79) s13
lemma s97:SF u_70 2039 9:=tZ (Y 0x3004014444857c06410448c57561578985845c0) s15
lemma s98:SF u_50 2039 7:=tZ (Y 0x78688820a8cb48c5105d12a0) s81
lemma s99:SF u_97 2039 8:=tZ (Y u_79) s23
lemma s100:SF u_69 2039 8:=tZ (Y 0x2002822c450578030200458288e1118c54421575c2) s23
set_option maxHeartbeats 0 in
lemma s101:SF u_36 2039 10:=pS u_53 38656089088 u_23 u_46 0x21862 [(u_50,8),(u_97,9),(u_69,9)] (I s98 (I s99 (I s100 a3)))
lemma s102:SF u_80 2039 8:=tZ (Y 0x2002822c45057803020045825ce6907118c544214e89040211d382) s23
lemma s103:SF 903303168 2039 8:=tZ (Y 0x4004815025855cd340001045719) s16
lemma s104:SF 13847808 2039 6:=tZ (Y 0x2002812c57807c18c560e650751014056157) s17
lemma s105:SF 886050048 2039 6:=tZ (Y 0x2002812c57807c18c501405615751859961a65c5da69c) s17
lemma s106:SF u_81 2039 6:=tZ (Y 0x1802812c57807c18c501205615749965c59c5dc) s17
lemma s107:SF u_48 2039 3:=tZ (Y 0x2002c57808c5014157) s12
set_option maxHeartbeats 0 in
lemma s108:SF u_42 2039 12:=pS u_24 u_108 u_1 0x820820820820820 0xa259658e39218a2 [(u_96,10),(u_70,10),(u_36,11),(u_50,8),(u_80,9),(903303168,9),(13847808,7),(886050048,7),(u_81,7),(u_48,4)] (I s96 (I s97 (I s101 (I s98 (I s102 (I s103 (I s104 (I s105 (I s106 (I s107 a3))))))))))
set_option maxHeartbeats 0 in
lemma s109:SF u_39 1919 13:=pS u_109 u_110 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s110:SF u_30 1911 13:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,14)] (I (sM 1911 s109) a3)
set_option maxHeartbeats 0 in
lemma s111:SF u_27 1911 13:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,14)] (I s110 a3)
set_option maxHeartbeats 0 in
lemma s112:SF u_16 1911 13:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,14)] (I s111 a3)
set_option maxHeartbeats 0 in
lemma q113:RF u_16 2039 13 [u_3]:=pR u_24 u_49 u_21 0x20 0x20 [(u_42,13)] (I s108 a3)
lemma s114:SF u_16 2039 13:=sSp u_3 1911 s112 q113
set_option maxHeartbeats 0 in
lemma q115:RF u_0 2039 14 [63]:=pR u_13 u_14 u_8 0x20 0x20 [(u_16,14)] (I s114 a3)
lemma s116:SF u_0 2039 14:=sSp 63 2038 (sM 2038 s39) q115
lemma s117:SF u_73 2031 9:=tZ (Y 0x70068104260474509989e81f) s13
lemma s118:SF u_96 2031 9:=tZ (Y 0x4805015845c570064160474568189e81f) s15
lemma s119:SF 920125494 2031 8:=tZ (Y 0x1006016426807454cc50d58e5d1701002042) s16
lemma s120:SF 58888028214 2031 8:=tZ (Y 0x10068164260074570089e81f) s18
lemma s121:SF 56720621568 2031 6:=tZ (Y 0x5005815c564060174568170081e89f7de) s17
lemma s122:SF u_54 2031 3:=tZ (Y 0x70074589e) s12
lemma s123:SF 886046720 2031 4:=tZ (Y 0x5005815c5640601745681700) s14
set_option maxHeartbeats 0 in
lemma s124:SF u_84 2031 10:=pS 17796431922 41105752068 u_23 u_47 0x259a3861 [(920125494,9),(58888028214,9),(56720621568,7),(u_54,4),(886046720,5)] (I s119 (I s120 (I s121 (I s122 (I s123 a3)))))
lemma s125:SF u_85 2031 8:=tZ (Y 0x64060110268274548c4cd58e5d134c702) s16
lemma s126:SF u_74 2031 6:=tZ (Y 0x70068100204474511809989e81f79f) s11
lemma s127:SF 872415284 2031 4:=tZ (Y 0x80101640601745681700) s14
lemma s128:SF 637534246 2031 4:=tZ (Y 0x80601640745681) s14
set_option maxHeartbeats 0 in
lemma s129:SF u_75 2031 12:=pS 18886950962 41106014213 u_6 u_133 0x9e79e58e18a2 [(u_73,10),(u_96,10),(u_84,11),(u_85,9),(u_74,7),(886046720,5),(872415284,5),(637534246,5)] (I s117 (I s118 (I s124 (I s125 (I s126 (I s123 (I s127 (I s128 a3))))))))
set_option maxHeartbeats 0 in
lemma s130:SF u_4 2027 13:=pS u_25 u_35 u_7 0x20 0x1f [(u_27,14)] (I (sW 2027 s91) a3)
set_option maxHeartbeats 0 in
lemma q131:RF u_4 2031 13 [u_12]:=pR u_25 u_35 u_7 0x20 0x20 [(u_75,13)] (I s129 a3)
lemma s132:SF u_4 2031 13:=sSp u_12 2027 s130 q131
set_option maxHeartbeats 0 in
lemma q133:RF u_0 2031 14 [4032]:=pR u_13 u_14 u_8 0x20 0x20 [(u_4,14)] (I s132 a3)
lemma s134:SF u_0 2031 14:=sSp 4032 2029 (sM 2029 s64) q133
lemma s135:SF 39728599077 2015 6:=tZ (Y 0x4800814c15c530638744b00604714b7868078cb) s46
set_option maxHeartbeats 0 in
lemma s136:SF u_76 2015 8:=pS 1073889314 40802201605 u_17 0x20 0x21 [(39728599077,7)] (I s135 a3)
lemma s137:SF 39738298368 2015 6:=tZ (Y 0x30038144550678780b8d34c61871cb) s46
lemma s138:SF u_58 2015 6:=tZ (Y 0x7867c78cb) s46
set_option maxHeartbeats 0 in
lemma s139:SF 40812306470 2015 7:=pS 8536098 40803770372 u_17 0 0 [] a3
lemma s140:SF u_33 2015 3:=tZ (Y 0x4805c500614b7868cb) s47
set_option maxHeartbeats 0 in
lemma s141:SF 41886314535 2015 10:=pS 1082277922 40804036613 u_126 u_47 0x268a38e1 [(u_76,9),(39738298368,7),(u_58,7),(40812306470,8),(u_33,4)] (I s136 (I s137 (I s138 (I s139 (I s140 a3)))))
lemma s142:SF 52626395136 2015 7:=tZ (Y 0x4004825855c678888b00c8ce08c15139144618820b) s40
set_option maxHeartbeats 0 in
lemma s143:SF 56922213696 2015 8:=pS 18266194240 38656019456 u_22 0 0 [] a3
lemma s144:SF u_69 2015 8:=tZ (Y 0x38650a80b490791897) s143
set_option maxHeartbeats 0 in
lemma s145:SF u_36 2015 10:=pS u_53 38656089088 u_23 u_46 0x21862 [(52626395136,8),(56922213696,9),(u_69,9)] (I s142 (I s143 (I s144 a3)))
lemma s146:SF u_29 2015 7:=tZ (Y 0x30010238244540678888b8c208618820b) s40
lemma s147:SF u_62 2015 6:=tZ (Y 0x30634744b4864c75cb7867c78cb) s46
lemma s148:SF u_41 2015 3:=tZ (Y 0x40644b4865cb8868cb) s47
set_option maxHeartbeats 0 in
lemma s149:SF 54774411315 2015 10:=pS 18266325042 36508086273 u_23 u_47 0x268e38a2 [(52626395136,8),(u_29,8),(u_62,7),(u_58,7),(u_41,4)] (I s142 (I s146 (I s147 (I s138 (I s148 a3)))))
lemma s150:SF 55834791220 2015 8:=tZ (Y 0x28258488508650680b18e49079111014e390417) s143
set_option maxHeartbeats 0 in
lemma s151:SF 57996435510 2015 9:=pS 17192599602 40803835908 u_23 0x820 0x961 [(40812306470,8),(u_41,4)] (I s139 (I s148 a3))
set_option maxHeartbeats 0 in
lemma s152:SF 40802347430 2015 7:=pS 147746 40802199684 u_17 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s153:SF 57996217782 2015 8:=pS 17192452402 40803765380 u_9 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s154:SF 57996438966 2015 11:=pS 17192599858 40803839108 u_1 0x820820820 0x9e28e18a2 [(u_69,9),(55834791220,9),(57996435510,10),(40802347430,8),(57996217782,9),(u_41,4)] (I s144 (I s150 (I s151 (I s152 (I s153 (I s148 a3))))))
lemma s155:SF u_43 2015 8:=tZ (Y u_79) s143
set_option maxHeartbeats 0 in
lemma s156:SF u_50 2015 6:=pS 1082130752 38656018432 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s157:SF u_37 2015 13:=pS u_77 u_95 u_21 0x20820820820820 0x269a49258628a2 [(41886314535,11),(u_36,11),(54774411315,11),(57996438966,12),(u_29,8),(u_43,9),(u_76,9),(u_58,7),(u_50,7)] (I s141 (I s145 (I s149 (I s154 (I s146 (I s155 (I s136 (I s138 (I s156 a3)))))))))
set_option maxHeartbeats 0 in
lemma q158:RF u_0 2015 14 [u_2]:=pR u_13 u_14 u_8 0x20 0x20 [(u_37,14)] (I s157 a3)
lemma s159:SF u_0 2015 14:=sSp u_2 1999 (sM 1999 s134) q158
set_option maxHeartbeats 0 in
lemma s160:SF u_39 1983 14:=pS u_109 u_110 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s161:SF u_30 1983 14:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,15)] (I s160 a3)
set_option maxHeartbeats 0 in
lemma s162:SF u_27 1983 14:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,15)] (I s161 a3)
set_option maxHeartbeats 0 in
lemma s163:SF u_16 1983 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,15)] (I s162 a3)
set_option maxHeartbeats 0 in
lemma s164:SF u_0 1983 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s163 a3)
set_option maxHeartbeats 0 in
lemma s165:SF u_39 1919 14:=pS u_109 u_110 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s166:SF u_30 1919 14:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,15)] (I s165 a3)
set_option maxHeartbeats 0 in
lemma s167:SF u_27 1919 14:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,15)] (I s166 a3)
set_option maxHeartbeats 0 in
lemma s168:SF u_16 1919 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,15)] (I s167 a3)
set_option maxHeartbeats 0 in
lemma s169:SF u_0 1919 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s168 a3)
set_option maxHeartbeats 0 in
lemma s170:SF u_111 1791 14:=pS 18266193920 40804024320 16777215 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s171:SF u_30 1791 14:=pS u_82 u_83 u_15 0x20 0x1f [(u_111,15)] (I s170 a3)
set_option maxHeartbeats 0 in
lemma s172:SF u_27 1791 14:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,15)] (I s171 a3)
set_option maxHeartbeats 0 in
lemma s173:SF u_16 1791 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,15)] (I s172 a3)
set_option maxHeartbeats 0 in
lemma s174:SF u_0 1791 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s173 a3)
set_option maxHeartbeats 0 in
lemma s175:SF u_39 1023 14:=pS u_109 u_110 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s176:SF u_30 1023 14:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,15)] (I s175 a3)
set_option maxHeartbeats 0 in
lemma s177:SF u_27 1023 14:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,15)] (I s176 a3)
set_option maxHeartbeats 0 in
lemma s178:SF u_16 1023 14:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,15)] (I s177 a3)
set_option maxHeartbeats 0 in
lemma s179:SF u_0 1023 14:=pS u_13 u_14 u_8 0x20 0x1f [(u_16,15)] (I s178 a3)
set_option maxHeartbeats 0 in
lemma s180:SF u_29 2047 6:=pS 18253742128 34359808001 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s181:SF u_76 2047 7:=pS 1073889314 40802201605 u_17 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s182:SF u_41 2047 3:=pS 17180000256 34359803904 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s183:SF u_60 2047 9:=pS 18253758514 40802267141 u_15 u_46 0x25862 [(u_29,7),(u_76,8),(u_41,4)] (I s180 (I s181 (I s182 a3)))
set_option maxHeartbeats 0 in
lemma s184:SF u_55 2047 6:=pS 1073742176 38654707717 u_26 0 0 [] a3
lemma s185:SF 153957 2047 6:=tZ (Y 0x3004020844457868888cb10e18e20e2ce) s180
lemma s186:SF u_33 2047 3:=tZ (Y 0x40044589e) s182
lemma s187:SF 137280 2047 3:=tZ (Y 0x8868cb40c18c2cc) s182
set_option maxHeartbeats 0 in
lemma s188:SF 41876093415 2047 9:=pS 1073889634 40802203781 u_9 u_47 0x259618a2 [(u_55,7),(153957,7),(u_76,8),(u_33,4),(137280,4)] (I s184 (I s185 (I s181 (I s186 (I s187 a3)))))
lemma s189:SF u_94 2047 6:=tZ (Y 0x2803024057864488008cb002085148888) s184
set_option maxHeartbeats 0 in
lemma s190:SF 56908537205 2047 9:=pS 18253758832 38654778373 u_23 0x820820 0x8a28a2 [(153957,7),(u_94,7),(u_55,7),(u_29,7)] (I s185 (I s189 (I s184 (I s180 a3))))
lemma s191:SF 2145 2047 3:=tZ (Y 0x4004458868cb) s182
lemma s192:SF u_68 2047 3:=tZ (Y 0x40c89e) s182
set_option maxHeartbeats 0 in
lemma s193:SF 54761045235 2047 9:=pS 18253742194 36507303041 u_9 u_47 0x259658a2 [(u_29,7),(u_94,7),(2145,4),(u_41,4),(u_68,4)] (I s180 (I s189 (I s191 (I s182 (I s192 a3)))))
set_option maxHeartbeats 0 in
lemma s194:SF 55834791220 2047 7:=pS 17180016944 38654774276 u_22 0 0 [] a3
lemma s195:SF 2340 2047 3:=tZ (Y 0x4024458888cb) s182
abbrev L196:List (ℕ×ℕ):=[(u_60,10),(41876093415,10),(56908537205,10),(54761045235,10),(u_94,7),(153957,7),(u_55,7),(55834791220,8),(u_76,8),(u_68,4),(u_33,4),(137280,4),(2340,4),(2145,4),(u_41,4)]
abbrev I196:List J:=j4 u_31 u_63 L196 (B 2047)
lemma hI196:I196=j4 u_31 u_63 L196 (B 2047):=rfl
abbrev f196 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_31 u_63 u_112 u_1 u_20 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r196:List h7:=r5 u_1 u_20 0x279e79e79e38e4924861861 11 [] u_31 I196
lemma c196:d0 u_31 u_63 u_112 u_1 u_20 0x279e79e79e38e4924861861 11 L196=true:=by decide +kernel
abbrev o196k:List (Bool×h7):=(r196).flatMap (fun s=>p0 u_31 u_1 u_20 10 (true,s))
set_option maxHeartbeats 0 in
lemma o196s_0:((o196k).take 42).all (f196 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o196s_1:(((o196k).drop 42).take 30).all (f196 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o196s_2:(((o196k).drop 72).take 17).all (f196 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o196s_d3:((o196k).drop 89).all (f196 10)=true:=by decide +kernel
lemma o196s:(o196k).all (f196 10)=true:=I9 o196s_0 (n7 o196s_1 (n7 o196s_2 o196s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o196:(r196).all (fun s=>!j8 u_31 u_63 u_112 u_1 u_20 11 true s.ls s.pz s.ws)=true:=P9 u_31 u_63 u_112 u_1 u_20 8 r196 (by decide +kernel) o196s
lemma s196:SF u_31 2047 11:=pSL hI196 c196 (I s183 (I s188 (I s190 (I s193 (I s189 (I s185 (I s184 (I s194 (I s181 (I s192 (I s186 (I s187 (I s195 (I s191 (I s182 a3))))))))))))))) o196
lemma s197:SF 53435633664 2047 6:=tZ (Y 0x60070474540c10089e) s180
lemma s198:SF 52626395136 2047 6:=tZ (Y 0x4805845c5) s180
lemma s199:SF u_54 2047 3:=tZ (Y 0x710751) s182
set_option maxHeartbeats 0 in
lemma s200:SF u_70 2047 8:=pS 18819973120 34628505600 u_17 u_46 0x24861 [(53435633664,7),(52626395136,7),(u_54,4)] (I s197 (I s198 (I s199 a3)))
lemma s201:SF 835132480 2045 8:=tZ (Y 0x1812823052014074811c250558d60e4c25d108170174504d151) s42
set_option maxHeartbeats 0 in
lemma s202:SF 52613352512 2013 8:=pS 18253611072 34359741440 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s203:SF 52344916992 1997 8:=pS 17716740096 34628176896 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s204:SF 35987130432 1933 8:=pS 1627390016 34359740416 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s205:SF u_113 909 9:=pS 18807259200 34628176896 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q206:RF u_113 1933 9 [u_19]:=pR 18807259200 34628176896 u_26 0x20 0x20 [(35987130432,9)] (I s204 a3)
lemma s207:SF u_113 1933 9:=sSp u_19 909 s205 q206
set_option maxHeartbeats 0 in
lemma q208:RF u_113 1997 9 [u_10]:=pR 18807259200 34628176896 u_26 0x20 0x20 [(52344916992,9)] (I s203 a3)
lemma s209:SF u_113 1997 9:=sSp u_10 1933 s207 q208
set_option maxHeartbeats 0 in
lemma q210:RF u_113 2013 9 [u_2]:=pR 18807259200 34628176896 u_26 0x20 0x20 [(52613352512,9)] (I s202 a3)
lemma s211:SF u_113 2013 9:=sSp u_2 1997 s209 q210
set_option maxHeartbeats 0 in
lemma s212:SF u_86 2013 9:=pS 18819842112 34628439040 u_17 0x20 0x1f [(u_113,10)] (I s211 a3)
set_option maxHeartbeats 0 in
lemma s213:SF u_114 2013 9:=pS 18819973184 34628508672 u_15 0x20 0x1f [(u_86,10)] (I s212 a3)
set_option maxHeartbeats 0 in
lemma q214:RF u_114 2045 9 [u_11]:=pR 18819973184 34628508672 u_15 0x20 0x20 [(835132480,9)] (I s201 a3)
lemma s215:SF u_114 2045 9:=sSp u_11 2013 s213 q214
set_option maxHeartbeats 0 in
lemma q216:RF u_114 2047 9 [4032]:=pR 18819973184 34628508672 u_15 0x20 0x20 [(u_70,9)] (I s200 a3)
lemma s217:SF u_114 2047 9:=sSp 4032 2045 s215 q216
lemma s218:SF 553785408 2031 4:=tZ (Y 0x1802c1305600001645051751445) s14
set_option maxHeartbeats 0 in
lemma q219:RF 553785408 2047 4 [u_2]:=pR 553779264 6144 255 0x20 0x20 [(137280,4)] (I s187 a3)
lemma s220:SF 553785408 2047 4:=sSp u_2 2031 s218 q219
set_option maxHeartbeats 0 in
lemma s221:SF 57797729600 2047 9:=pS 18874515776 38923213824 u_9 u_47 0x249658a2 [(53435633664,7),(u_94,7),(u_54,4),(137280,4),(553785408,5)] (I s197 (I s189 (I s199 (I s187 (I s220 a3)))))
lemma s222:SF u_51 2047 6:=tZ (Y 0x1802042c57808848c500c10e390151312414457) s180
set_option maxHeartbeats 0 in
lemma s223:SF 630610240 2031 7:=pS 629293376 1316864 4294967295 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q224:RF 630610240 2047 7 [u_2]:=pR 629293376 1316864 4294967295 0x20 0x20 [(u_51,7)] (I s222 a3)
lemma s225:SF 630610240 2047 7:=sSp u_2 2031 s223 q224
set_option maxHeartbeats 0 in
lemma s226:SF 903303168 2047 7:=pS 633487360 269815808 u_17 0 0 [] a3
lemma s227:SF u_48 2047 3:=tZ (Y 0x8888cb2102d1414457) s182
lemma s228:SF 9586944 2047 4:=tZ (Y 0x20638c60c751314457) s220
lemma s229:SF 562300992 2047 4:=tZ (Y 0x48c5d1) s220
set_option maxHeartbeats 0 in
lemma s230:SF u_64 2047 9:=pS 633487680 269818880 u_9 u_133 0x924925961862 [(u_51,7),(630610240,8),(903303168,8),(u_48,4),(137280,4),(9586944,5),(562300992,5),(553785408,5)] (I s222 (I s225 (I s226 (I s227 (I s187 (I s228 (I s229 (I s220 a3))))))))
lemma s231:SF u_50 2047 6:=tZ (Y 0x4805025c5) s184
lemma s232:SF u_80 2047 7:=tZ (Y 0x5025845c568e710751) s194
lemma s233:SF u_57 2047 3:=tZ (Y 0x8868cb1902d1412457) s182
set_option maxHeartbeats 0 in
lemma s234:SF u_71 2047 9:=pS u_107 38924454912 u_9 0x820820 0x965862 [(u_50,7),(u_80,8),(u_57,4),(u_54,4)] (I s231 (I s232 (I s233 (I s199 a3))))
lemma s235:SF u_36 2047 9:=tZ (Y u_79) s190
lemma s236:SF u_69 2047 7:=tZ (Y 0x5025845c5) s194
lemma s237:SF 40358906176 2031 7:=tZ (Y 0x1802012c248568038150c5cd78181164534c04c7588c544015860c300) (sW 2046 s16)
set_option maxHeartbeats 0 in
lemma q238:RF 40358906176 2047 7 [u_2]:=pR 1702887744 38656018432 u_17 0x20 0x20 [(u_50,7)] (I s231 a3)
lemma s239:SF 40358906176 2047 7:=sSp u_2 2031 s237 q238
set_option maxHeartbeats 0 in
lemma s240:SF u_42 2047 11:=pS u_24 u_108 u_1 u_115 0x9e79e38e3924861861862 [(u_70,9),(u_114,10),(57797729600,10),(u_64,10),(u_71,10),(u_36,10),(u_94,7),(u_51,7),(u_80,8),(u_69,8),(40358906176,8),(u_54,4),(137280,4),(u_48,4)] (I s200 (I s217 (I s221 (I s230 (I s234 (I s235 (I s189 (I s222 (I s232 (I s236 (I s239 (I s199 (I s187 (I s227 a3))))))))))))))
lemma s241:SF 57797512565 2047 9:=tZ (Y u_79) s234
lemma s242:SF u_85 2047 7:=tZ (Y 0x70060168474500c04e1101514123134d4396457499) s226
lemma s243:SF 35442130944 2047 3:=tZ (Y 0x4905d189e) s182
lemma s244:SF 52344913968 2047 4:=tZ (Y 0x60474510614b70c8918c644b18b) s220
set_option maxHeartbeats 0 in
lemma s245:SF u_44 2047 9:=pS 18819842098 36809998337 u_9 u_47 0x24965961 [(u_85,8),(u_33,4),(u_54,4),(35442130944,4),(52344913968,5)] (I s242 (I s186 (I s199 (I s243 (I s244 a3)))))
lemma s246:SF u_55 2046 7:=tZ (Y 0x30040244578688800a8cb08a14a20a2a0) s81
set_option maxHeartbeats 0 in
lemma s247:SF 39738149221 2046 7:=pS 1082130784 38656018437 u_17 0x20 0x1f [(u_55,8)] (I s246 a3)
set_option maxHeartbeats 0 in
lemma q248:RF 39738149221 2047 7 [63]:=pR 1082130784 38656018437 u_17 0x20 0x20 [(u_50,7)] (I s231 a3)
lemma s249:SF 39738149221 2047 7:=sSp 63 2046 s247 q248
set_option maxHeartbeats 0 in
lemma s250:SF 41886157287 2047 9:=pS 1082130786 40804026501 u_126 0x20820820820 0x259659618a2 [(u_55,7),(u_50,7),(39738149221,8),(u_33,4),(2145,4),(35442130944,4),(u_48,4)] (I s184 (I s231 (I s249 (I s186 (I s191 (I s243 (I s227 a3)))))))
set_option maxHeartbeats 0 in
lemma s251:SF 855638016 1023 8:=pS 553648128 301989888 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s252:SF 851968000 1015 8:=pS 549453824 302514176 511 0 0 [] a3
lemma s253:SF 13369344 951 8:=tZ (Y 0x712653616757496) s251
set_option maxHeartbeats 0 in
lemma s254:SF 834928640 935 8:=pS 566231040 268697600 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s255:SF u_87 807 9:=pS 566231040 302776320 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q256:RF u_87 935 9 [u_3]:=pR 566231040 302776320 65535 0x20 0x20 [(834928640,9)] (I s254 a3)
lemma s257:SF u_87 935 9:=sSp u_3 807 s255 q256
set_option maxHeartbeats 0 in
lemma q258:RF u_87 951 9 [u_2]:=pR 566231040 302776320 65535 0x20 0x20 [(13369344,9)] (I s253 a3)
lemma s259:SF u_87 951 9:=sSp u_2 935 s257 q258
set_option maxHeartbeats 0 in
lemma q260:RF u_87 1015 9 [u_10]:=pR 566231040 302776320 65535 0x20 0x20 [(851968000,9)] (I s252 a3)
lemma s261:SF u_87 1015 9:=sSp u_10 951 s259 q260
set_option maxHeartbeats 0 in
lemma q262:RF u_87 1023 9 [u_5]:=pR 566231040 302776320 65535 0x20 0x20 [(855638016,9)] (I s251 a3)
lemma s263:SF u_87 1023 9:=sSp u_5 1015 s261 q262
set_option maxHeartbeats 0 in
lemma s264:SF u_98 1021 9:=pS 566231104 302779520 u_17 0x20 0x1f [(u_87,10)] (I (sM 1021 s263) a3)
set_option maxHeartbeats 0 in
lemma s265:SF u_99 1021 9:=pS 566231154 302779521 u_23 0x20 0x1f [(u_98,10)] (I s264 a3)
set_option maxHeartbeats 0 in
lemma q266:RF u_99 2045 9 [u_19]:=pR 566231154 302779521 u_23 0x20 0x20 [(596379875,9)] (I s45 a3)
lemma s267:SF u_99 2045 9:=sSp u_19 1021 s265 q266
set_option maxHeartbeats 0 in
lemma s268:SF 54760836288 2013 10:=pS 18253611072 36507225216 32767 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s269:SF 55616474304 2013 10:=pS 18807259200 36809215104 u_17 0x20 0x1f [(54760836288,11)] (I s268 a3)
set_option maxHeartbeats 0 in
lemma s270:SF 55629843648 2013 10:=pS 18819842112 36810001536 u_9 0x20 0x1f [(55616474304,11)] (I s269 a3)
set_option maxHeartbeats 0 in
lemma s271:SF u_45 2013 10:=pS u_116 u_127 u_6 0x20 0x1f [(55629843648,11)] (I s270 a3)
set_option maxHeartbeats 0 in
lemma q272:RF u_45 2045 10 [u_11]:=pR u_116 u_127 u_6 0x20 0x20 [(u_99,10)] (I s267 a3)
lemma s273:SF u_45 2045 10:=sSp u_11 2013 s271 q272
set_option maxHeartbeats 0 in
lemma q274:RF u_45 2047 10 [4032]:=pR u_116 u_127 u_6 0x20 0x20 [(u_44,10)] (I s245 a3)
lemma s275:SF u_45 2047 10:=sSp 4032 2045 s273 q274
lemma s276:SF 56706993460 2047 7:=tZ (Y 0x68e710751) s194
lemma s277:SF 920125494 2047 7:=tZ (Y 0x60170268474504c08e1101514d2312414396457652594) s226
lemma s278:SF u_88 2045 8:=tZ (Y 0x80206512698) (sW 2045 s267)
set_option maxHeartbeats 0 in
lemma q279:RF u_88 2047 8 [4032]:=pR 616562994 303565956 u_23 0x20 0x20 [(920125494,8)] (I s277 a3)
lemma s280:SF u_88 2047 8:=sSp 4032 2045 s278 q279
lemma s281:SF u_84 2015 8:=tZ (Y 0x64d68e710751) (sW 2015 s151)
set_option maxHeartbeats 0 in
lemma q282:RF u_84 2047 8 [u_11]:=pR 17796431922 41105752068 u_23 0x20 0x20 [(920125494,8)] (I s277 a3)
lemma s283:SF u_84 2047 8:=sSp u_11 2015 s281 q282
lemma s284:SF 613419264 2047 4:=tZ (Y 0x20650c5d1698) s220
lemma s285:SF 603982116 2047 4:=tZ (Y 0x302445086188148698) s220
lemma s286:SF 52357496832 2047 4:=tZ (Y 0x5865cb70c89160674b8c644b18b) s220
set_option maxHeartbeats 0 in
lemma s287:SF u_128 2047 10:=pS 17796432178 41105755268 u_1 0x820820820820820 0x9659669a68618a2 [(u_80,8),(56706993460,8),(u_88,9),(u_84,9),(u_48,4),(2340,4),(u_54,4),(613419264,5),(603982116,5),(52357496832,5)] (I s232 (I s276 (I s280 (I s283 (I s227 (I s195 (I s199 (I s284 (I s285 (I s286 a3))))))))))
lemma s288:SF u_129 2031 10:=tZ (Y 0x8020150000438510628758118740b60d64568b7517937c78018d714d2cd5cd053) s80
set_option maxHeartbeats 0 in
lemma s289:SF u_117 2031 10:=pS 1702887778 40837580933 u_1 0x20 0x1f [(u_129,11)] (I s288 a3)
set_option maxHeartbeats 0 in
lemma q290:RF u_117 2047 10 [u_2]:=pR 1702887778 40837580933 u_1 0x20 0x20 [(41886157287,10)] (I s250 a3)
lemma s291:SF u_117 2047 10:=sSp u_2 2031 s289 q290
set_option maxHeartbeats 0 in
lemma s292:SF u_130 2047 8:=pS 1702887458 40837578757 u_9 0x20 0x24 [(u_33,4)] (I s186 a3)
set_option maxHeartbeats 0 in
lemma s293:SF 54774205683 2047 8:=pS 18266194034 36508011649 u_23 0x20 0x24 [(u_57,4)] (I s233 a3)
set_option maxHeartbeats 0 in
lemma s294:SF u_40 2047 12:=pS u_104 u_105 u_7 u_131 0xa28a238e39259618618a28a2 [(u_71,10),(57797512565,10),(u_44,10),(41886157287,10),(u_45,11),(u_128,11),(u_117,11),(u_50,7),(u_55,7),(u_85,8),(u_88,9),(u_130,9),(54774205683,9),(u_33,4),(u_48,4),(u_57,4)] (I s234 (I s241 (I s245 (I s250 (I s275 (I s287 (I s291 (I s231 (I s184 (I s242 (I s280 (I s292 (I s293 (I s186 (I s227 (I s233 a3))))))))))))))))
lemma s295:SF u_118 2047 8:=tZ (Y 0x4805845c5) s200
lemma s296:SF 654471207 2047 7:=tZ (Y 0x4805815025c540d00d04d14d719) s226
lemma s297:SF 14377014 2047 7:=tZ (Y 0x60170268474504c48d58e5105d108d313113153) s226
set_option maxHeartbeats 0 in
lemma s298:SF 937390135 2047 10:=pS 633487410 303902725 u_6 0x820820 0x8a28a2 [(654471207,8),(14377014,8),(u_85,8),(903303168,8)] (I s296 (I s297 (I s242 (I s226 a3))))
lemma s299:SF 14155776 1911 8:=tZ (Y 0x7136546167574d6) s251
lemma s300:SF 13369344 1847 8:=tZ (Y 0x6527136167574964d6) s251
set_option maxHeartbeats 0 in
lemma s301:SF 10223616 1591 8:=pS 8388608 1835008 7 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s302:SF u_65 567 9:=pS 12582912 1835008 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q303:RF u_65 1591 9 [u_19]:=pR 12582912 1835008 63 0x20 0x20 [(10223616,9)] (I s301 a3)
lemma s304:SF u_65 1591 9:=sSp u_19 567 s302 q303
set_option maxHeartbeats 0 in
lemma q305:RF u_65 1847 9 [u_18]:=pR 12582912 1835008 63 0x20 0x20 [(13369344,9)] (I s300 a3)
lemma s306:SF u_65 1847 9:=sSp u_18 1591 s304 q305
set_option maxHeartbeats 0 in
lemma q307:RF u_65 1911 9 [u_10]:=pR 12582912 1835008 63 0x20 0x20 [(14155776,9)] (I s299 a3)
lemma s308:SF u_65 1911 9:=sSp u_10 1847 s306 q307
set_option maxHeartbeats 0 in
lemma s309:SF u_111 1911 9:=pS 18266193920 40804024320 16777215 0x20 0x1f [(u_65,10)] (I s308 a3)
set_option maxHeartbeats 0 in
lemma s310:SF u_119 1911 9:=pS 18266341376 40804102144 u_89 0x20 0x1f [(u_111,10)] (I s309 a3)
set_option maxHeartbeats 0 in
lemma q311:RF u_119 2039 9 [u_3]:=pR 18266341376 40804102144 u_89 0x20 0x20 [(u_97,9)] (I s99 a3)
lemma s312:SF u_119 2039 9:=sSp u_3 1911 s310 q311
set_option maxHeartbeats 0 in
lemma s313:SF u_28 2038 10:=pS u_72 u_90 u_1 0x20 0x1f [(u_124,11)] (I (sW 2038 s28) a3)
set_option maxHeartbeats 0 in
lemma q314:RF u_28 2039 10 [63]:=pR u_72 u_90 u_1 0x20 0x20 [(u_119,10)] (I s312 a3)
lemma s315:SF u_28 2039 10:=sSp 63 2038 s313 q314
set_option maxHeartbeats 0 in
lemma q316:RF u_28 2047 10 [u_5]:=pR u_72 u_90 u_1 0x20 0x20 [(u_60,10)] (I s183 a3)
lemma s317:SF u_28 2047 10:=sSp u_5 2039 s315 q316
lemma s318:SF 889409589 2047 7:=tZ (Y u_79) s226
abbrev L319:List (ℕ×ℕ):=[(u_118,9),(u_70,9),(u_44,10),(937390135,11),(u_28,11),(u_29,7),(654471207,8),(u_76,8),(920125494,8),(889409589,8),(14377014,8),(u_85,8),(903303168,8),(u_130,9)]
abbrev I319:List J:=j4 u_4 u_25 L319 (B 2047)
lemma hI319:I319=j4 u_4 u_25 L319 (B 2047):=rfl
abbrev f319 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_4 u_25 u_35 u_7 u_115 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r319:List h7:=r5 u_7 u_115 0x8e49249249249618628e3 12 [] u_4 I319
lemma c319:d0 u_4 u_25 u_35 u_7 u_115 0x8e49249249249618628e3 12 L319=true:=by decide +kernel
abbrev o319k:List (Bool×h7):=(r319).flatMap (fun s=>p0 u_4 u_7 u_115 11 (true,s))
set_option maxHeartbeats 0 in
lemma o319s_0:((o319k).take 23).all (f319 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o319s_1:(((o319k).drop 23).take 17).all (f319 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o319s_2:(((o319k).drop 40).take 25).all (f319 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o319s_3:(((o319k).drop 65).take 10).all (f319 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o319s_d4:((o319k).drop 75).all (f319 11)=true:=by decide +kernel
lemma o319s:(o319k).all (f319 11)=true:=I9 o319s_0 (n7 o319s_1 (n7 o319s_2 (n7 o319s_3 o319s_d4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o319:(r319).all (fun s=>!j8 u_4 u_25 u_35 u_7 u_115 12 true s.ls s.pz s.ws)=true:=P9 u_4 u_25 u_35 u_7 u_115 9 r319 (by decide +kernel) o319s
lemma s319:SF u_4 2047 12:=pSL hI319 c319 (I s295 (I s200 (I s245 (I s298 (I s317 (I s180 (I s296 (I s181 (I s277 (I s318 (I s297 (I s242 (I s226 (I s292 a3)))))))))))))) o319
lemma s320:SF 654473703 2047 9:=tZ (Y 0x4805815025c528700740d04d0871471cd719) s230
lemma s321:SF 889412981 2047 9:=tZ (Y u_79) s230
lemma s322:SF 57996438966 2047 10:=tZ (Y 0x64d68e710751) s287
abbrev L323:List (ℕ×ℕ):=[(u_31,12),(u_42,12),(u_40,13),(u_4,13),(u_70,9),(u_118,9),(54761045235,10),(u_44,10),(654473703,10),(889412981,10),(41886157287,10),(u_64,10),(57996438966,11),(u_128,11),(u_51,7)]
def I323:List J:=[⟨55,0xffffffff000000000000000ffff,0xc010030020040180600c0100401000000000010084000010413183,0xffffffff000000000000000ce7c,0xc010030020040180600c0100401ffffffff001008400001041ce7c,0xc010030020040180600c0100401000000000010084000010410000,0x1000040000000001000040,0,0x1000040000000001000040,0x41001041041040041001⟩,⟨3520,0xfffff00000000000000000000fff0000,0x300e00c01c038060180300e000000030060304010002084038e4204,0xfffff00000000000000000000c710000,0x300e00c01c038060180300efffff00300603040100020840c714204,0x300e00c01c038060180300e00000003006030401000208400004204,0x40041040000,0,0x40041040000,0x1041041041001000001041⟩,⟨225280,0x1fffff00000000000000000000007ff0000000,0xc0300700e00c038060000000380601c0180c08200080138e0100408,0x1fffff00000000000000000000004710000000,0xc0300700e00c038061fffff0380601c0180c0820008014710100408,0xc0300700e00c038060000000380601c0180c0820008010000100408,0x40001000040000001000,0,0x40001000040000001000,0x1001040041001041040041⟩,⟨u_65,0x3ffffe0000000000000000000000003ff8000000000,0x700c0380300300000001c0300c0180e00e0300040111ce0104200010,0x3ffffe0000000000000000000000002318000000000,0x700c0380300303ffffe1c0300c0180e00e0300040112318104200010,0x700c0380300300000001c0300c0180e00e0300040110000104200010,0x41001040000001,0,0x41001040000001,0x1041041000040001041040⟩,⟨u_66,0xffffffffc00000000000000000000000000fffc000000000000,0x80300000000000c0080600c030060300100401006660100000000820,0xffffffffc00000000000000000000000000999c000000000000,0x80300ffffffffcc0080600c03006030010040100999c100000000820,0x80300000000000c0080600c030060300100401000000100000000820,0x1001001000001000000001,0,0x1001001000001000000001,0x40040041040041041040⟩,⟨u_91,0xfffff00000000000000000000000000000000fff0000000000000000,0xc00c01c030070180300c0380c00e0180e388802004208008040,0xfffff000000000000000000000000000000001c70000000000000000,0xfffffc00c01c030070180300c0380c00e01801c78802004208008040,0xc00c01c030070180300c0380c00e01800008802004208008040,0x1000040041000000000000,0,0x1000040041000000000000,0x41001000041041041041⟩,⟨u_10,0x3ff000001ffc0000000000003ff0000000003f007c0000003f0000,0x14400091122000088220441104c0002402814007001c420820311081,0x3ff000001ffc0000000000003ff0000000003800600000000e0000,0x147ff091123ffc088220441104fff0240281403800604208200e1081,0x14400091122000088220441104c00024028140000000420820001081,0x41000000000000000000,0,0x41000000000000000000,0x1000041041041041041041⟩,⟨u_3,0x1ff000000000000000007f,0xa9152524644549521c8a9162590aa54935200208222084104082007c,0x1ff0000000000000000003,0xa9152524644549521c8a9162590aa549353ff2082220841040820003,0xa9152524644549521c8a9162590aa549352002082220841040820000,0x1000040040000041000040,0,0x1000040040000041000040,0x41001001041000041001⟩,⟨u_18,0xffe00000000003ffffc00000000000000f800003ffc00000,0x40881a02000a06012051080000111880480a0410098108031c402102,0xffe00000000003ffffc000000000000006000000e3800000,0x40881a02ffea060120510bffffd11880480a041006010800e3802102,0x40881a02000a06012051080000111880480a04100001080000002102,0x41041000000,0,0x41041000000,0x1041041041000000041041⟩,⟨u_19,0xffc00000000000007fe0000000000000ffe00fc000001f8000000f80,0x224048088090a40004208422044212000491c0444011a081040e00,0xffc00000000000007fe0000000000000ffe00e0000000e0000000180,0xffe24048088090a47fe4208422044212ffe49e0044400e2081040180,0x224048088090a40004208422044212000490004440002081040000,0x1000001001000000000000,0,0x1000001001000000000000,0x41040040041041041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI323:I323=j4 u_0 u_13 L323 (B 2047):=by rfl
abbrev f323 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_13 u_14 u_8 u_20 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r323:List h7:=r5 u_8 u_20 0x278e39249249249658618a2 14 [u_19,u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63] u_0 I323
lemma c323:d0 u_0 u_13 u_14 u_8 u_20 0x278e39249249249658618a2 14 L323=true:=by decide +kernel
abbrev o323k:List (Bool×h7):=(r323).flatMap (fun s=>p0 u_0 u_8 u_20 13 (true,s))
abbrev o323k2:List (Bool×h7):=(o323k).flatMap (p0 u_0 u_8 u_20 12)
set_option maxHeartbeats 0 in
lemma o323s2_0:((o323k2).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_1:(((o323k2).drop 10).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_2:(((o323k2).drop 14).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_3:(((o323k2).drop 18).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_4:(((o323k2).drop 22).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_5:(((o323k2).drop 23).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_6:(((o323k2).drop 24).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_7:(((o323k2).drop 26).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_8:(((o323k2).drop 29).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_9:(((o323k2).drop 30).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_10:(((o323k2).drop 34).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_11:(((o323k2).drop 37).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_12:(((o323k2).drop 42).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_13:(((o323k2).drop 47).take 12).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_14:(((o323k2).drop 59).take 6).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_15:(((o323k2).drop 65).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_16:(((o323k2).drop 72).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_17:(((o323k2).drop 82).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_18:(((o323k2).drop 86).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_19:(((o323k2).drop 96).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_20:(((o323k2).drop 103).take 18).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_21:(((o323k2).drop 121).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_22:(((o323k2).drop 130).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_23:(((o323k2).drop 140).take 28).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_24:(((o323k2).drop 168).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_25:(((o323k2).drop 173).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_26:(((o323k2).drop 178).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_27:(((o323k2).drop 180).take 6).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_28:(((o323k2).drop 186).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_29:(((o323k2).drop 187).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_30:(((o323k2).drop 190).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_31:(((o323k2).drop 193).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_32:(((o323k2).drop 195).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_33:(((o323k2).drop 198).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_34:(((o323k2).drop 202).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_35:(((o323k2).drop 206).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_36:(((o323k2).drop 207).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_37:(((o323k2).drop 216).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_38:(((o323k2).drop 221).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_39:(((o323k2).drop 222).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_40:(((o323k2).drop 223).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_41:(((o323k2).drop 225).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_42:(((o323k2).drop 234).take 6).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_43:(((o323k2).drop 240).take 12).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_44:(((o323k2).drop 252).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_45:(((o323k2).drop 254).take 6).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_46:(((o323k2).drop 260).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_47:(((o323k2).drop 269).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_48:(((o323k2).drop 278).take 13).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_49:(((o323k2).drop 291).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_50:(((o323k2).drop 292).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_51:(((o323k2).drop 296).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_52:(((o323k2).drop 306).take 15).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_53:(((o323k2).drop 321).take 21).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_54:(((o323k2).drop 342).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_55:(((o323k2).drop 345).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_56:(((o323k2).drop 346).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_57:(((o323k2).drop 347).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_58:(((o323k2).drop 348).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_59:(((o323k2).drop 352).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_60:(((o323k2).drop 354).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_61:(((o323k2).drop 357).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_62:(((o323k2).drop 359).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_63:(((o323k2).drop 366).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_64:(((o323k2).drop 371).take 10).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_65:(((o323k2).drop 381).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_66:(((o323k2).drop 382).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_67:(((o323k2).drop 385).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_68:(((o323k2).drop 390).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_69:(((o323k2).drop 395).take 11).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_70:(((o323k2).drop 406).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_71:(((o323k2).drop 413).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_72:(((o323k2).drop 422).take 25).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_73:(((o323k2).drop 447).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_74:(((o323k2).drop 454).take 6).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_75:(((o323k2).drop 460).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_76:(((o323k2).drop 465).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_77:(((o323k2).drop 466).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_78:(((o323k2).drop 467).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_79:(((o323k2).drop 470).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_80:(((o323k2).drop 471).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_81:(((o323k2).drop 475).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_82:(((o323k2).drop 476).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_83:(((o323k2).drop 479).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_84:(((o323k2).drop 481).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_85:(((o323k2).drop 484).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_86:(((o323k2).drop 489).take 16).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_87:(((o323k2).drop 505).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_88:(((o323k2).drop 510).take 18).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_89:(((o323k2).drop 528).take 36).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_90:(((o323k2).drop 564).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_91:(((o323k2).drop 565).take 8).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_92:(((o323k2).drop 573).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_93:(((o323k2).drop 576).take 8).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_94:(((o323k2).drop 584).take 11).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_95:(((o323k2).drop 595).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_96:(((o323k2).drop 604).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_97:(((o323k2).drop 608).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_98:(((o323k2).drop 613).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_99:(((o323k2).drop 615).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_100:(((o323k2).drop 622).take 15).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_101:(((o323k2).drop 637).take 1).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_102:(((o323k2).drop 638).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_103:(((o323k2).drop 642).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_104:(((o323k2).drop 647).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_105:(((o323k2).drop 654).take 12).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_106:(((o323k2).drop 666).take 8).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_107:(((o323k2).drop 674).take 20).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_108:(((o323k2).drop 694).take 41).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_109:(((o323k2).drop 735).take 58).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_110:(((o323k2).drop 793).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_111:(((o323k2).drop 795).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_112:(((o323k2).drop 797).take 3).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_113:(((o323k2).drop 800).take 11).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_114:(((o323k2).drop 811).take 2).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_115:(((o323k2).drop 813).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_116:(((o323k2).drop 820).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_117:(((o323k2).drop 824).take 4).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_118:(((o323k2).drop 828).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_119:(((o323k2).drop 833).take 13).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_120:(((o323k2).drop 846).take 13).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_121:(((o323k2).drop 859).take 5).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_122:(((o323k2).drop 864).take 15).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_123:(((o323k2).drop 879).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_124:(((o323k2).drop 888).take 7).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_125:(((o323k2).drop 895).take 15).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_126:(((o323k2).drop 910).take 9).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_127:(((o323k2).drop 919).take 20).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_128:(((o323k2).drop 939).take 18).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_129:(((o323k2).drop 957).take 8).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_130:(((o323k2).drop 965).take 21).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_131:(((o323k2).drop 986).take 15).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_132:(((o323k2).drop 1001).take 33).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_133:(((o323k2).drop 1034).take 22).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_134:(((o323k2).drop 1056).take 27).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_135:(((o323k2).drop 1083).take 51).all (f323 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o323s2_d136:((o323k2).drop 1134).all (f323 12)=true:=by decide +kernel
lemma o323s2:(o323k2).all (f323 12)=true:=I9 o323s2_0 (n7 o323s2_1 (n7 o323s2_2 (n7 o323s2_3 (n7 o323s2_4 (n7 o323s2_5 (n7 o323s2_6 (n7 o323s2_7 (n7 o323s2_8 (n7 o323s2_9 (n7 o323s2_10 (n7 o323s2_11 (n7 o323s2_12 (n7 o323s2_13 (n7 o323s2_14 (n7 o323s2_15 (n7 o323s2_16 (n7 o323s2_17 (n7 o323s2_18 (n7 o323s2_19 (n7 o323s2_20 (n7 o323s2_21 (n7 o323s2_22 (n7 o323s2_23 (n7 o323s2_24 (n7 o323s2_25 (n7 o323s2_26 (n7 o323s2_27 (n7 o323s2_28 (n7 o323s2_29 (n7 o323s2_30 (n7 o323s2_31 (n7 o323s2_32 (n7 o323s2_33 (n7 o323s2_34 (n7 o323s2_35 (n7 o323s2_36 (n7 o323s2_37 (n7 o323s2_38 (n7 o323s2_39 (n7 o323s2_40 (n7 o323s2_41 (n7 o323s2_42 (n7 o323s2_43 (n7 o323s2_44 (n7 o323s2_45 (n7 o323s2_46 (n7 o323s2_47 (n7 o323s2_48 (n7 o323s2_49 (n7 o323s2_50 (n7 o323s2_51 (n7 o323s2_52 (n7 o323s2_53 (n7 o323s2_54 (n7 o323s2_55 (n7 o323s2_56 (n7 o323s2_57 (n7 o323s2_58 (n7 o323s2_59 (n7 o323s2_60 (n7 o323s2_61 (n7 o323s2_62 (n7 o323s2_63 (n7 o323s2_64 (n7 o323s2_65 (n7 o323s2_66 (n7 o323s2_67 (n7 o323s2_68 (n7 o323s2_69 (n7 o323s2_70 (n7 o323s2_71 (n7 o323s2_72 (n7 o323s2_73 (n7 o323s2_74 (n7 o323s2_75 (n7 o323s2_76 (n7 o323s2_77 (n7 o323s2_78 (n7 o323s2_79 (n7 o323s2_80 (n7 o323s2_81 (n7 o323s2_82 (n7 o323s2_83 (n7 o323s2_84 (n7 o323s2_85 (n7 o323s2_86 (n7 o323s2_87 (n7 o323s2_88 (n7 o323s2_89 (n7 o323s2_90 (n7 o323s2_91 (n7 o323s2_92 (n7 o323s2_93 (n7 o323s2_94 (n7 o323s2_95 (n7 o323s2_96 (n7 o323s2_97 (n7 o323s2_98 (n7 o323s2_99 (n7 o323s2_100 (n7 o323s2_101 (n7 o323s2_102 (n7 o323s2_103 (n7 o323s2_104 (n7 o323s2_105 (n7 o323s2_106 (n7 o323s2_107 (n7 o323s2_108 (n7 o323s2_109 (n7 o323s2_110 (n7 o323s2_111 (n7 o323s2_112 (n7 o323s2_113 (n7 o323s2_114 (n7 o323s2_115 (n7 o323s2_116 (n7 o323s2_117 (n7 o323s2_118 (n7 o323s2_119 (n7 o323s2_120 (n7 o323s2_121 (n7 o323s2_122 (n7 o323s2_123 (n7 o323s2_124 (n7 o323s2_125 (n7 o323s2_126 (n7 o323s2_127 (n7 o323s2_128 (n7 o323s2_129 (n7 o323s2_130 (n7 o323s2_131 (n7 o323s2_132 (n7 o323s2_133 (n7 o323s2_134 (n7 o323s2_135 o323s2_d136)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o323s:(o323k).all (f323 13)=true:=X6 u_0 u_13 u_14 u_8 u_20 10 o323k (by decide +kernel) o323s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o323:(r323).all (fun s=>!j8 u_0 u_13 u_14 u_8 u_20 14 true s.ls s.pz s.ws)=true:=P9 u_0 u_13 u_14 u_8 u_20 11 r323 (by decide +kernel) o323s
lemma q323:RF u_0 2047 14 [u_19,u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=pRL hI323 c323 (I s196 (I s240 (I s294 (I s319 (I s200 (I s295 (I s193 (I s245 (I s320 (I s321 (I s250 (I s230 (I s322 (I s287 (I s222 a3))))))))))))))) o323
lemma q324:RF u_0 2047 14 [u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_19 1023 s179 q323
lemma q325:RF u_0 2047 14 [u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_18 1791 s174 q324
lemma q326:RF u_0 2047 14 [u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_3 1919 s169 q325
lemma q327:RF u_0 2047 14 [u_11,u_2,u_5,u_12,4032,63]:=rSp u_10 1983 s164 q326
lemma q328:RF u_0 2047 14 [u_2,u_5,u_12,4032,63]:=rSp u_11 2015 s159 q327
lemma q329:RF u_0 2047 14 [u_5,u_12,4032,63]:=rSp u_2 2031 s134 q328
lemma q330:RF u_0 2047 14 [u_12,4032,63]:=rSp u_5 2039 s116 q329
lemma q331:RF u_0 2047 14 [4032,63]:=rSp u_12 2043 s95 q330
lemma q332:RF u_0 2047 14 [63]:=rSp 4032 2045 s64 q331
lemma q333:RF u_0 2047 14 []:=rSp 63 2046 s39 q332
lemma s334:SF u_0 2047 14:=g6 q333
lemma s335:SF 587204835 4094 6:=tZ (Y 0x8c044104478630700b1871d02c489841911d619) s180
lemma s336:SF u_74 4094 6:=tZ (Y 0x8c044104460c65074488c31f) s180
lemma s337:SF 7633633287 4094 6:=tZ (Y 0x2c01418c260664868000878809f) s184
lemma s338:SF u_55 4094 6:=tZ (Y 0x8c02c244578618800a3021502108902a0810) s189
lemma s339:SF 7516193223 4094 6:=tZ (Y 0x2c01418c200778809f) s184
lemma s340:SF 637536678 4094 6:=tZ (Y 0x404408c208430778800b21041989a11d) s180
lemma s341:SF 41875933671 4094 7:=tZ (Y 0x2c01418c25c10077884870471d47d4094) s249
lemma s342:SF 587204835 4030 7:=tZ (Y 0x2c01810422051420071c260c64e75144c30e) s40
set_option maxHeartbeats 0 in
lemma s343:SF 654313959 4030 7:=pS 620757346 33556613 u_17 0x20 0x1f [(587204835,8)] (I s342 a3)
set_option maxHeartbeats 0 in
lemma q344:RF 654313959 4094 7 [u_10]:=pR 620757346 33556613 u_17 0x20 0x20 [(637536678,7)] (I s340 a3)
lemma s345:SF 654313959 4094 7:=sSp u_10 4030 s343 q344
lemma s346:SF 195 4094 3:=tZ (Y 0x8c0441886407007) s182
lemma s347:SF 3221225475 4094 3:=tZ (Y 0x8c044101089e41f) s182
lemma s348:SF 2145 4094 3:=tZ (Y 0x8c044588640b00b) s182
lemma s349:SF 2340 4094 3:=tZ (Y 0x8c244588840b08b) s182
lemma s350:SF 100663302 4094 3:=tZ (Y 0x4418c205009041989a65a) s182
lemma s351:SF u_33 4094 3:=tZ (Y 0x8c044501089e) s182
set_option maxHeartbeats 0 in
lemma s352:SF u_129 4094 10:=pS 1694499170 40835745925 u_23 u_115 0x9a69a69a68a28e38e38e3 [(587204835,7),(u_74,7),(7633633287,7),(u_55,7),(7516193223,7),(637536678,7),(41875933671,8),(654313959,8),(195,4),(3221225475,4),(2145,4),(2340,4),(100663302,4),(u_33,4)] (I s335 (I s336 (I s337 (I s338 (I s339 (I s340 (I s341 (I s345 (I s346 (I s347 (I s348 (I s349 (I s350 (I s351 a3))))))))))))))
set_option maxHeartbeats 0 in
lemma s353:SF 10223655 4086 11:=pS 8388642 1835013 32767 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s354:SF 41886154791 4086 11:=pS 1082130466 40804024325 4294967295 0x20 0x1f [(10223655,12)] (I s353 a3)
set_option maxHeartbeats 0 in
lemma s355:SF u_130 4086 11:=pS 1702887458 40837578757 u_9 0x20 0x1f [(41886154791,12)] (I s354 a3)
set_option maxHeartbeats 0 in
lemma s356:SF u_117 4086 11:=pS 1702887778 40837580933 u_1 0x20 0x1f [(u_130,12)] (I s355 a3)
set_option maxHeartbeats 0 in
lemma q357:RF u_117 4094 11 [u_5]:=pR 1702887778 40837580933 u_1 0x20 0x20 [(u_129,11)] (I s352 a3)
lemma s358:SF u_117 4094 11:=sSp u_5 4086 s356 q357
lemma s359:SF u_73 3070 9:=tZ (Y 0x8c04415c474500c0501101526567d079831649c61c89c59c) s97
set_option maxHeartbeats 0 in
lemma s360:SF u_91 2815 10:=pS 18253611008 40802189312 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s361:SF u_39 2815 10:=pS u_109 u_110 u_34 0x20 0x1f [(u_91,11)] (I s360 a3)
set_option maxHeartbeats 0 in
lemma s362:SF u_120 2814 10:=pS 18874368050 41104179205 u_15 0x20 0x1f [(u_39,11)] (I (sM 2814 s361) a3)
set_option maxHeartbeats 0 in
lemma q363:RF u_120 3070 10 [u_18]:=pR 18874368050 41104179205 u_15 0x20 0x20 [(u_73,10)] (I s359 a3)
lemma s364:SF u_120 3070 10:=sSp u_18 2814 s362 q363
lemma s365:SF 14417975 3062 11:=tZ (Y 0x64060170274468500c04d08e110151352313414456397516597) (sW 2027 s89)
set_option maxHeartbeats 0 in
lemma s366:SF u_124 3062 11:=pS 18266193970 40804024325 u_15 0x20 0x1f [(14417975,12)] (I s365 a3)
set_option maxHeartbeats 0 in
lemma s367:SF u_75 3062 11:=pS 18886950962 41106014213 u_6 0x20 0x1f [(u_124,12)] (I s366 a3)
set_option maxHeartbeats 0 in
lemma q368:RF u_75 3070 11 [u_5]:=pR 18886950962 41106014213 u_6 0x20 0x20 [(u_120,11)] (I s364 a3)
lemma s369:SF u_75 3070 11:=sSp u_5 3062 s367 q368
set_option maxHeartbeats 0 in
lemma s370:SF 3510 3068 11:=pS 306 3204 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s371:SF 3445 3004 11:=pS 368 3077 65535 0 0 [] a3
lemma s372:SF 3315 2876 11:=tZ (Y 0x80206) s370
lemma s373:SF 1495 2620 11:=tZ (Y 0x1011412872c7) s371
set_option maxHeartbeats 0 in
lemma q374:RF 3575 2620 12 [u_32]:=pR 370 3205 u_34 0x20 0x20 [(1495,12)] (I s373 a3)
lemma s375:SF 3575 2620 12:=sSp u_32 572 (sW 572 s33) q374
set_option maxHeartbeats 0 in
lemma q376:RF 3575 2876 12 [u_18]:=pR 370 3205 u_34 0x20 0x20 [(3315,12)] (I s372 a3)
lemma s377:SF 3575 2876 12:=sSp u_18 2620 s375 q376
set_option maxHeartbeats 0 in
lemma q378:RF 3575 3004 12 [u_3]:=pR 370 3205 u_34 0x20 0x20 [(3445,12)] (I s371 a3)
lemma s379:SF 3575 3004 12:=sSp u_3 2876 s377 q378
set_option maxHeartbeats 0 in
lemma q380:RF 3575 3068 12 [u_10]:=pR 370 3205 u_34 0x20 0x20 [(3510,12)] (I s370 a3)
lemma s381:SF 3575 3068 12:=sSp u_10 3004 s379 q380
set_option maxHeartbeats 0 in
lemma s382:SF 59055803895 3068 12:=pS 18253611378 40802192517 u_15 0x20 0x1f [(3575,13)] (I s381 a3)
set_option maxHeartbeats 0 in
lemma s383:SF 59978550775 3068 12:=pS 18874368370 41104182405 u_6 0x20 0x1f [(59055803895,13)] (I s382 a3)
set_option maxHeartbeats 0 in
lemma s384:SF u_40 3068 12:=pS u_104 u_105 u_7 0x20 0x1f [(59978550775,13)] (I s383 a3)
set_option maxHeartbeats 0 in
lemma q385:RF u_40 3070 12 [4032]:=pR u_104 u_105 u_7 0x20 0x20 [(u_75,12)] (I s369 a3)
lemma s386:SF u_40 3070 12:=sSp 4032 3068 s384 q385
set_option maxHeartbeats 0 in
lemma q387:RF u_40 4094 12 [u_19]:=pR u_104 u_105 u_7 0x20 0x20 [(u_117,12)] (I s358 a3)
lemma s388:SF u_40 4094 12:=sSp u_19 3070 s386 q387
set_option maxHeartbeats 0 in
lemma s389:SF 225335 4090 13:=pS 147506 77829 u_34 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s390:SF u_60 4090 13:=pS 18253758514 40802267141 u_15 0x20 0x1f [(225335,14)] (I s389 a3)
set_option maxHeartbeats 0 in
lemma s391:SF u_103 4090 13:=pS 18874515506 41104257029 u_6 0x20 0x1f [(u_60,14)] (I s390 a3)
set_option maxHeartbeats 0 in
lemma s392:SF u_4 4090 13:=pS u_25 u_35 u_7 0x20 0x1f [(u_103,14)] (I s391 a3)
set_option maxHeartbeats 0 in
lemma s393:SF u_0 4090 13:=pS u_13 u_14 u_8 0x20 0x1f [(u_4,14)] (I s392 a3)
set_option maxHeartbeats 0 in
lemma q394:RF u_0 4094 13 [u_12]:=pR u_13 u_14 u_8 0x20 0x20 [(u_40,13)] (I s388 a3)
lemma s395:SF u_0 4094 13:=sSp u_12 4090 s393 q394
lemma s396:SF u_36 4093 9:=tZ (Y 0x4805025845c51464488ca08c810784) s190
lemma s397:SF u_100 4093 6:=tZ (Y 0x2805025855c61482c08c00021887888880a0) s184
lemma s398:SF 22554084672 4093 6:=tZ (Y 0x1802042851404448c048c51058400c310784420) s180
set_option maxHeartbeats 0 in
lemma s399:SF u_86 4093 7:=pS 18819842112 34628439040 u_17 0 0 [] a3
lemma s400:SF u_132 4093 3:=tZ (Y 0x4488ca210290420) s182
lemma s401:SF u_57 4093 3:=tZ (Y 0x4468cb1902d0412897497) s182
set_option maxHeartbeats 0 in
lemma s402:SF u_71 4093 9:=pS u_107 38924454912 u_9 u_47 0x259618a2 [(u_100,7),(22554084672,7),(u_86,8),(u_132,4),(u_57,4)] (I s397 (I s398 (I s399 (I s400 (I s401 a3)))))
lemma s403:SF u_51 4093 6:=tZ (Y 0x1802042c54401448c440c10e38c880312014797497) s180
lemma s404:SF 13048896 4093 6:=tZ (Y 0x2803024051464488c0806012796197496597) s184
lemma s405:SF u_48 4093 3:=tZ (Y 0x4488cb2102d0414897517) s182
lemma s406:SF 4457536 4093 3:=tZ (Y 0x4468ca190290412896496) s182
set_option maxHeartbeats 0 in
lemma s407:SF u_64 4093 9:=pS 633487680 269818880 u_9 0x820820 0x9658a2 [(u_51,7),(13048896,7),(u_48,4),(4457536,4)] (I s403 (I s404 (I s405 (I s406 a3))))
lemma s408:SF 56908537152 4093 7:=tZ (Y 0x1823047851424488ca084810) s194
lemma s409:SF 5244160 4093 3:=tZ (Y 0x4488ca210290414896516) s182
lemma s410:SF 137280 4093 3:=tZ (Y 0x4468cb40c18c88c2cc) s182
abbrev L411:List (ℕ×ℕ):=[(u_36,10),(u_71,10),(u_64,10),(u_51,7),(13048896,7),(u_100,7),(22554084672,7),(56908537152,8),(u_86,8),(4457536,4),(5244160,4),(u_57,4),(u_48,4),(u_132,4),(137280,4)]
def I411:List J:=[⟨217088,0x7fe000000000ff00,0x1106304310003088402026304,0x7fe0000000009c00,0x1106304317fe3088402029c04,0x1106304310003088402020004,0x41041041001040000040,0,0x41041041001040000040,0x1000000000040001041001⟩,⟨13893632,0xff8000000001ff0000,0x6218408001884100814cc0448,0xff8000000001330000,0x6218408ff9884100815330448,0x6218408001884100814000448,0x1040000000040000000000,0,0x1040000000040000000000,0x1041041001041041041⟩,⟨889192448,0x3ffff0000000003fe000000,0x400000402108210128100000,0x3ffff0000000002d6000000,0x43ffff4021082102d6100000,0x400000402108210000100000,0x1041041040041041040001,0,0x1041041040041041040001,0x1000000001040⟩,⟨56908316672,0x7fc000000000007fc00000000,0x20830864210c63241008880,0x7fc000000000001cc00000000,0x7fe0830864210c1ce41008880,0x20830864210c00241008880,0x1001041040000001041000,0,0x1001041040000001041000,0x40000001041040000041⟩,⟨1090785344,0x7c003f000000f83c0e00000f,0x300a500110885000c0644210c,0x7c003f000000f83008000003,0x37ca53f110885f83008442103,0x300a500110885000000442100,0x41001000000040000000,0,0x41001000000040000000,0x1000040041041001041041⟩,⟨4363141376,0xfc00003ff000070000ff0,0x4230018825000521050880cc0,0xfc00003ff000020000330,0x4230fd88253ff521020880330,0x4230018825000521000880000,0x1000040041000001000000,0,0x1000040041000001000000,0x41001000041040041041⟩,⟨17452565504,0x780000007800007c0001f0000,0x54524568252a29c128134211,0x78000000780000600000c0000,0x7d452456fa52a2e01280c4211,0x54524568252a280128004211,0x1001040000000000040000,0,0x1001040000000000040000,0x40001041041041001041⟩,⟨34905131008,0x3f000f87c00000381e0f000,0x8808a2048250842281209022,0x3f000f87c00000100c06000,0x8bf8a2fcfe50842100c06022,0x8808a2048250842000000022,0x40001040001000000000,0,0x40001040001000000000,0x1001040001040041041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI411:I411=j4 u_42 u_24 L411 (B 4093):=by rfl
abbrev f411 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_42 u_24 u_108 u_1 u_20 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r411:List h7:=r5 u_1 u_20 0x279e79e79e38e4924921861 11 [] u_42 I411
lemma c411:d0 u_42 u_24 u_108 u_1 u_20 0x279e79e79e38e4924921861 11 L411=true:=by decide +kernel
abbrev o411k:List (Bool×h7):=(r411).flatMap (fun s=>p0 u_42 u_1 u_20 10 (true,s))
set_option maxHeartbeats 0 in
lemma o411s_0:((o411k).take 28).all (f411 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o411s_1:(((o411k).drop 28).take 40).all (f411 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o411s_2:(((o411k).drop 68).take 25).all (f411 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o411s_3:(((o411k).drop 93).take 5).all (f411 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o411s_4:(((o411k).drop 98).take 11).all (f411 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o411s_d5:((o411k).drop 109).all (f411 10)=true:=by decide +kernel
lemma o411s:(o411k).all (f411 10)=true:=I9 o411s_0 (n7 o411s_1 (n7 o411s_2 (n7 o411s_3 (n7 o411s_4 o411s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o411:(r411).all (fun s=>!j8 u_42 u_24 u_108 u_1 u_20 11 true s.ls s.pz s.ws)=true:=P9 u_42 u_24 u_108 u_1 u_20 8 r411 (by decide +kernel) o411s
lemma s411:SF u_42 4093 11:=pSL hI411 c411 (I s396 (I s402 (I s407 (I s403 (I s404 (I s397 (I s398 (I s408 (I s399 (I s406 (I s409 (I s401 (I s405 (I s400 (I s410 a3))))))))))))))) o411
set_option maxHeartbeats 0 in
lemma s412:SF 3445 4092 11:=pS 368 3077 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s413:SF 55834578228 4060 11:=pS 17179869488 38654708740 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s414:SF 52613352561 3996 11:=pS 18253611120 34359741441 u_26 0 0 [] a3
lemma s415:SF u_55 3740 11:=tZ (Y 0x2802c200420510689e8e0) s413
lemma s416:SF 22548579669 2716 11:=tZ (Y 0x2802c218408514889e8e0) s414
set_option maxHeartbeats 0 in
lemma s417:SF u_43 668 12:=pS 18253611376 38654708741 u_22 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q418:RF u_43 2716 12 [u_32]:=pR 18253611376 38654708741 u_22 0x20 0x20 [(22548579669,12)] (I s416 a3)
lemma s419:SF u_43 2716 12:=sSp u_32 668 s417 q418
set_option maxHeartbeats 0 in
lemma q420:RF u_43 3740 12 [u_19]:=pR 18253611376 38654708741 u_22 0x20 0x20 [(u_55,12)] (I s415 a3)
lemma s421:SF u_43 3740 12:=sSp u_19 2716 s419 q420
set_option maxHeartbeats 0 in
lemma q422:RF u_43 3996 12 [u_18]:=pR 18253611376 38654708741 u_22 0x20 0x20 [(52613352561,12)] (I s414 a3)
lemma s423:SF u_43 3996 12:=sSp u_18 3740 s421 q422
set_option maxHeartbeats 0 in
lemma q424:RF u_43 4060 12 [u_10]:=pR 18253611376 38654708741 u_22 0x20 0x20 [(55834578228,12)] (I s413 a3)
lemma s425:SF u_43 4060 12:=sSp u_10 3996 s423 q424
set_option maxHeartbeats 0 in
lemma q426:RF u_43 4092 12 [u_11]:=pR 18253611376 38654708741 u_22 0x20 0x20 [(3445,12)] (I s412 a3)
lemma s427:SF u_43 4092 12:=sSp u_11 4060 s425 q426
set_option maxHeartbeats 0 in
lemma s428:SF 57797512565 4092 12:=pS 18874368368 38923144197 u_9 0x20 0x1f [(u_43,13)] (I s427 a3)
set_option maxHeartbeats 0 in
lemma s429:SF 57811406197 4092 12:=pS 18886951280 38924454917 u_1 0x20 0x1f [(57797512565,13)] (I s428 a3)
set_option maxHeartbeats 0 in
lemma s430:SF 57811623285 4092 12:=pS 18887098736 38924524549 0x7fffffffffffffffffffffffffffffffffff 0x20 0x1f [(57811406197,13)] (I s429 a3)
set_option maxHeartbeats 0 in
lemma q431:RF 57811623285 4093 12 [63]:=pR 18887098736 38924524549 0x7fffffffffffffffffffffffffffffffffff 0x20 0x20 [(u_42,12)] (I s411 a3)
lemma s432:SF 57811623285 4093 12:=sSp 63 4092 s430 q431
lemma s433:SF 41876093376 3965 7:=tZ (Y 0x1813027851418c744880d) s152
lemma s434:SF 24696157632 3965 7:=tZ (Y 0x1812823054418c71482c24023487c804e1c278e808088222) s152
set_option maxHeartbeats 0 in
lemma s435:SF 59056029120 3965 9:=pS 18253758784 40802270336 u_89 0x820 0x861 [(41876093376,8),(24696157632,8)] (I s433 (I s434 a3))
set_option maxHeartbeats 0 in
lemma s436:SF 10385856 3965 7:=pS 8536384 1849472 u_17 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s437:SF 41886316992 3965 9:=pS 1082278208 40804038784 u_126 0x820 0x861 [(10385856,8),(41876093376,8)] (I s436 (I s433 a3))
lemma s438:SF 24702186944 3965 9:=tZ (Y 0x2062ca80c7cd78e8d04115125d6462) s437
lemma s439:SF 24702092736 3965 7:=tZ (Y 0x2062ca58c78d7ce8115125cc88c38d311) s436
set_option maxHeartbeats 0 in
lemma s440:SF 41886157248 3965 6:=pS 1082130752 40804026496 4294967295 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s441:SF u_38 3965 11:=pS u_53 u_121 u_59 u_133 0x9249238e1861 [(59056029120,10),(41886316992,10),(24702186944,10),(24702092736,8),(10385856,8),(u_100,7),(13048896,7),(41886157248,7)] (I s435 (I s437 (I s438 (I s439 (I s436 (I (sM 3965 s397) (I (sM 3965 s404) (I s440 a3))))))))
lemma s442:SF 905973120 3949 11:=tZ (Y 0x1c02012822c54805c15024c5640685702741) s353
lemma s443:SF 922750400 3885 12:=tZ (Y 0x1801c12022842c55c04815825044c5601645684702740141001) (sW 2038 s27)
set_option maxHeartbeats 0 in
lemma q444:RF 922750400 3949 12 [u_10]:=pR 620757312 301993088 u_34 0x20 0x20 [(905973120,12)] (I s442 a3)
lemma s445:SF 922750400 3949 12:=sSp u_10 3885 s443 q444
set_option maxHeartbeats 0 in
lemma s446:SF 59978550720 3949 12:=pS 18874368320 41104182400 u_15 0x20 0x1f [(922750400,13)] (I s445 a3)
set_option maxHeartbeats 0 in
lemma s447:SF u_106 3949 12:=pS u_107 41106017408 u_1 0x20 0x1f [(59978550720,13)] (I s446 a3)
set_option maxHeartbeats 0 in
lemma s448:SF u_16 3949 12:=pS u_24 u_49 u_21 0x20 0x1f [(u_106,13)] (I s447 a3)
set_option maxHeartbeats 0 in
lemma q449:RF u_16 3965 12 [u_2]:=pR u_24 u_49 u_21 0x20 0x20 [(u_38,12)] (I s441 a3)
lemma s450:SF u_16 3965 12:=sSp u_2 3949 s448 q449
set_option maxHeartbeats 0 in
lemma q451:RF u_0 3965 13 [63]:=pR u_13 u_14 u_8 0x20 0x20 [(u_16,13)] (I s450 a3)
lemma s452:SF u_0 3965 13:=sSp 63 3964 (sM 3964 s395) q451
set_option maxHeartbeats 0 in
lemma q453:RF u_0 4093 13 [u_3]:=pR u_13 u_14 u_8 0x20 0x20 [(57811623285,13)] (I s432 a3)
lemma s454:SF u_0 4093 13:=sSp u_3 3965 s452 q453
lemma s455:SF 22548664341 4091 6:=tZ (Y 0x80020410530638540b8c61a2) s184
lemma s456:SF u_101 4091 6:=tZ (Y 0x4078000218410534538840b8c51487c2802222) s184
lemma s457:SF 5368729600 4091 3:=tZ (Y 0x8cc44e31089e420) s182
set_option maxHeartbeats 0 in
lemma s458:SF 24696156183 4091 8:=pS 18253627410 6442528773 u_17 u_46 0x24861 [(22548664341,7),(u_101,7),(5368729600,4)] (I s455 (I s456 (I s457 a3)))
set_option maxHeartbeats 0 in
lemma q459:RF u_60 4091 9 [u_32]:=pR 18253758514 40802267141 u_15 0x20 0x20 [(24696156183,9)] (I s458 a3)
lemma s460:SF u_60 4091 9:=sSp u_32 2043 (sM 2043 s183) q459
lemma s461:SF 5857302 4091 6:=tZ (Y 0x4078000218410534538840b8c51488130942164d4) s184
lemma s462:SF 55848419328 4091 6:=tZ (Y 0x3805045855cc4408d014040488010c81e31e780) s180
lemma s463:SF u_56 4091 6:=tZ (Y 0x8040088410538c44c8c014c81e31e) s180
set_option maxHeartbeats 0 in
lemma s464:SF 57996435510 4091 9:=pS 17192599602 40803835908 u_23 0x820820 0x8a28a2 [(5857302,7),(55848419328,7),(u_56,7),(u_101,7)] (I s461 (I s462 (I s463 (I s456 a3))))
lemma s465:SF 22554169344 4091 6:=tZ (Y 0x30038240548650858b8c01422c28060880061a2) s184
lemma s466:SF 14377014 4091 7:=tZ (Y 0x78148218460504408810b8cd5ce2d075114881321668e356411) s239
lemma s467:SF 57996435456 3963 7:=tZ (Y 0x4065877c880b88c1cd18e2ce2118d23533144533974975d4) s436
set_option maxHeartbeats 0 in
lemma q468:RF 57996435456 4091 7 [u_3]:=pR 17192599552 40803835904 u_17 0x20 0x20 [(55848419328,7)] (I s462 a3)
lemma s469:SF 57996435456 4091 7:=sSp u_3 3963 s467 q468
lemma s470:SF 24582 4091 3:=tZ (Y 0x8814028cd44e04208e34e) s182
set_option maxHeartbeats 0 in
lemma s471:SF 41886314535 4091 8:=pS 1082277922 40804036613 u_126 0x20 0x24 [(24582,4)] (I s470 a3)
set_option maxHeartbeats 0 in
lemma s472:SF 54774411315 4091 8:=pS 18266325042 36508086273 u_23 0 0 [] a3
lemma s473:SF 81940 4091 3:=tZ (Y 0x40288444e8c208e) s182
lemma s474:SF u_41 4091 3:=tZ (Y 0x4004458c089e) s186
lemma s475:SF u_68 4091 3:=tZ (Y 0x8cc31089e) s182
abbrev L476:List (ℕ×ℕ):=[(24696156183,9),(u_60,10),(57996435510,10),(5857302,7),(55848419328,7),(22554169344,7),(u_56,7),(u_101,7),(22548664341,7),(14377014,8),(57996435456,8),(41886314535,9),(54774411315,9),(81940,4),(u_41,4),(u_68,4),(5368729600,4),(24582,4)]
def I476:List J:=[⟨55,0x1fffff80000007ff,0x3083060c2000000020000b63,0x1fffff800000049c,0x3083060c3fffff8020000c9c,0x3083060c2000000020000800,0x1041000001000000041000000,0,0x1041000001000000041000000,0x40000041040041041000041041⟩,⟨u_65,0x7ffe00000000001fe00000,0x70c000070c70386008fc08008,0x7ffe000000000010200000,0x70c7ffe70c703860090208008,0x70c000070c703860080008008,0x41041040000001041000000041,0,0x41041040000001041000000041,0x1041040000041041000⟩,⟨u_91,0x7ff8000000000007fe0000000,0x60e183181c187710110410,0x7ff80000000000008e0000000,0x7ffe0e183181c1808f0110410,0x60e183181c180010110410,0x40000040000040000000040000,0,0x40000040000040000000040000,0x1041001041001041041001041⟩,⟨1074008065,0xf80000000000007e0000000,0x150050a146120a280e2421121,0xf8000000000000700000000,0x15f850a146120a28702421121,0x150050a146120a28002421121,0x40001040001040041001041000,0,0x40001040001040041001041000,0x1040001040001000040000041⟩,⟨2148016130,0x1f800000001f,0x2852830a18a4540110484201c,0x1f8000000003,0x2852830a18a455f9104842003,0x2852830a18a45401104842000,0x1041040000001001041000000,0,0x1041040000001001041000000,0x40000001041040040000041041⟩,⟨4296032260,0x3e00000000001f800,0x428c24548140a0c2209018a42,0x3e000000000007000,0x428c2454bf40a0c2209007242,0x428c24548140a0c2209000242,0x41001000000000000000000,0,0x41001000000000000000000,0x41000040041041041041041041⟩,⟨17184129040,0x7f000fe00001fe07801e000e0,0x21000000080010800284080,0x7f000fe00001fe07001c00060,0x7f210fe00009fe17001c84060,0x21000000080010000084000,0x41040000040000000000000000,0,0x41040000040000000000000000,0x1041001041041041041041⟩,⟨34368258080,0x7f01fc1fe000001e1e0700,0x80020010104410100400,0x7f01fc1fe000000e0e0300,0x7f81fe1ff010440e0e0300,0x80020010104400000000,0x41000040000001040040040001,0,0x41000040000001040040040001,0x41001041040001001001040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI476:I476=j4 u_28 u_72 L476 (B 4091):=by rfl
abbrev f476 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_28 u_72 u_90 u_1 u_134 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r476:List h7:=r5 u_1 u_134 0x9e79e79e28a38e4924924921862 11 [] u_28 I476
lemma c476:d0 u_28 u_72 u_90 u_1 u_134 0x9e79e79e28a38e4924924921862 11 L476=true:=by decide +kernel
abbrev o476k:List (Bool×h7):=(r476).flatMap (fun s=>p0 u_28 u_1 u_134 10 (true,s))
set_option maxHeartbeats 0 in
lemma o476s_0:((o476k).take 32).all (f476 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o476s_1:(((o476k).drop 32).take 22).all (f476 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o476s_2:(((o476k).drop 54).take 41).all (f476 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o476s_3:(((o476k).drop 95).take 29).all (f476 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o476s_4:(((o476k).drop 124).take 15).all (f476 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o476s_d5:((o476k).drop 139).all (f476 10)=true:=by decide +kernel
lemma o476s:(o476k).all (f476 10)=true:=I9 o476s_0 (n7 o476s_1 (n7 o476s_2 (n7 o476s_3 (n7 o476s_4 o476s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o476:(r476).all (fun s=>!j8 u_28 u_72 u_90 u_1 u_134 11 true s.ls s.pz s.ws)=true:=P9 u_28 u_72 u_90 u_1 u_134 8 r476 (by decide +kernel) o476s
lemma s476:SF u_28 4091 11:=pSL hI476 c476 (I s458 (I s460 (I s464 (I s461 (I s462 (I s465 (I s463 (I s456 (I s455 (I s466 (I s469 (I s471 (I s472 (I s473 (I s474 (I s475 (I s457 (I s470 a3)))))))))))))))))) o476
set_option maxHeartbeats 0 in
lemma s477:SF 889409536 4075 11:=pS 620904448 268505088 32767 0 0 [] a3
lemma s478:SF 922972160 3947 12:=tZ (Y 0x30634738840a44b2c618875861a) s445
set_option maxHeartbeats 0 in
lemma q479:RF 922972160 4075 12 [u_3]:=pR 620904448 302067712 u_34 0x20 0x20 [(889409536,12)] (I s477 a3)
lemma s480:SF 922972160 4075 12:=sSp u_3 3947 s478 q479
set_option maxHeartbeats 0 in
lemma s481:SF 59978772480 4075 12:=pS 18874515456 41104257024 u_15 0x20 0x1f [(922972160,13)] (I s480 a3)
set_option maxHeartbeats 0 in
lemma s482:SF u_27 4075 12:=pS u_61 u_78 u_1 0x20 0x1f [(59978772480,13)] (I s481 a3)
set_option maxHeartbeats 0 in
lemma s483:SF u_4 4075 12:=pS u_25 u_35 u_7 0x20 0x1f [(u_27,13)] (I s482 a3)
set_option maxHeartbeats 0 in
lemma q484:RF u_4 4091 12 [u_2]:=pR u_25 u_35 u_7 0x20 0x20 [(u_28,12)] (I s476 a3)
lemma s485:SF u_4 4091 12:=sSp u_2 4075 s483 q484
set_option maxHeartbeats 0 in
lemma q486:RF u_0 4091 13 [4032]:=pR u_13 u_14 u_8 0x20 0x20 [(u_4,13)] (I s485 a3)
lemma s487:SF u_0 4091 13:=sSp 4032 4089 (sM 4089 s454) q486
lemma s488:SF 52626197568 4087 6:=tZ (Y 0x1802842c57800043054855905d18c5150884) s180
lemma s489:SF u_81 4087 6:=tZ (Y 0x1802842c57803040054845905d18c445015089841c11d61c) s180
lemma s490:SF u_57 4087 3:=tZ (Y 0x88640b18b2d18d2457497) s182
set_option maxHeartbeats 0 in
lemma s491:SF u_86 4087 8:=pS 18819842112 34628439040 u_17 u_46 0x24861 [(52626197568,7),(u_81,7),(u_57,4)] (I s488 (I s489 (I s490 a3)))
lemma s492:SF 886050048 3831 7:=tZ (Y 0x2805025855c614808b68c70e75118844c30e) s40
lemma s493:SF 55848206336 3799 8:=tZ (Y 0x50658a5cb8c678a88b80a2ca18a) s202
set_option maxHeartbeats 0 in
lemma s494:SF 56720621568 3799 8:=pS 17796431872 38924189696 u_26 0x20 0x1f [(55848206336,9)] (I s493 a3)
set_option maxHeartbeats 0 in
lemma s495:SF u_80 3799 8:=pS 17796432128 38924192768 u_22 0x20 0x1f [(56720621568,9)] (I s494 a3)
set_option maxHeartbeats 0 in
lemma q496:RF u_80 3831 8 [u_11]:=pR 17796432128 38924192768 u_22 0x20 0x20 [(886050048,8)] (I s492 a3)
lemma s497:SF u_80 3831 8:=sSp u_11 3799 s495 q496
lemma s498:SF u_96 3767 9:=tZ (Y 0x50668a80b8d22c65d675679818a49c616896) s212
set_option maxHeartbeats 0 in
lemma s499:SF u_71 3767 9:=pS u_107 38924454912 u_9 0x20 0x1f [(u_96,10)] (I s498 a3)
set_option maxHeartbeats 0 in
lemma q500:RF u_71 3831 9 [u_10]:=pR u_107 38924454912 u_9 0x20 0x20 [(u_80,9)] (I s497 a3)
lemma s501:SF u_71 3831 9:=sSp u_10 3767 s499 q500
set_option maxHeartbeats 0 in
lemma q502:RF u_71 4087 9 [u_18]:=pR u_107 38924454912 u_9 0x20 0x20 [(u_86,9)] (I s491 a3)
lemma s503:SF u_71 4087 9:=sSp u_18 3831 s501 q502
lemma s504:SF u_36 4087 9:=tZ (Y 0x4805025845c578618800a30b80b20e0903918ca2d0144444884290) s190
lemma s505:SF 357912576 4087 6:=tZ (Y 0x30038240548650858b8002020858c62c579819a01c69c) s184
lemma s506:SF 13847808 4087 6:=tZ (Y 0x2002842c57803040053848841118d4456157517) s180
set_option maxHeartbeats 0 in
lemma s507:SF u_64 4087 9:=pS 633487680 269818880 u_9 u_46 0x228a2 [(357912576,7),(13847808,7),(u_81,7)] (I s505 (I s506 (I s489 a3)))
lemma s508:SF u_102 4087 9:=tZ (Y 0x30638840a44b80650a68b8d22ca5d675679818a49c616896) s234
lemma s509:SF u_50 4087 6:=tZ (Y 0x4805025c578800b8c2) s184
lemma s510:SF 886050048 4087 6:=tZ (Y 0x2002842c57803040055045905d18c445015089a41c11d69c) s180
lemma s511:SF 5592384 4087 6:=tZ (Y 0x28030238578618840b80220508b8d22d4156496) s184
lemma s512:SF 5244160 4087 3:=tZ (Y 0x88840a20a2918d4456516) s182
lemma s513:SF 289669120 4087 3:=tZ (Y 0x4905918d089841c) s182
lemma s514:SF u_48 4087 3:=tZ (Y 0x88840b20b2d18d4457517) s182
set_option maxHeartbeats 0 in
lemma s515:SF u_42 4087 11:=pS u_24 u_108 u_1 0x820820820820820820 0x9e79e4924921861862 [(u_86,9),(u_71,10),(u_36,10),(u_64,10),(u_102,10),(u_50,7),(886050048,7),(u_81,7),(5592384,7),(5244160,4),(289669120,4),(u_48,4)] (I s491 (I s503 (I s504 (I s507 (I s508 (I s509 (I s510 (I s489 (I s511 (I s512 (I s513 (I s514 a3))))))))))))
set_option maxHeartbeats 0 in
lemma s516:SF 55629840384 3959 8:=pS 18819842048 36809998336 u_22 0 0 [] a3
lemma s517:SF 58902187392 3959 9:=tZ (Y 0x2864c75c848650b58c64d68e71174618c44e30e89e8e0) s437
lemma s518:SF u_98 3959 7:=tZ (Y 0x5c64c728848850b58c60d64e7112c874818c20c44d34e30e) s436
lemma s519:SF 54774205632 3959 7:=tZ (Y 0x5c64c728850848b58c78d7ce8918c820c44d34e) s436
set_option maxHeartbeats 0 in
lemma s520:SF 42540468672 3959 8:=pS 1702887744 40837580928 u_9 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s521:SF u_106 3959 11:=pS u_107 41106017408 u_1 u_47 0x228e3862 [(55629840384,9),(58902187392,10),(u_98,8),(54774205632,8),(42540468672,9)] (I s516 (I s517 (I s518 (I s519 (I s520 a3)))))
lemma s522:SF 14643200 3955 12:=tZ (Y 0x30634738840a44b1c62c67d28d38148967974974d7) (sW 2013 s58)
set_option maxHeartbeats 0 in
lemma s523:SF u_119 3955 12:=pS 18266341376 40804102144 u_89 0x20 0x1f [(14643200,13)] (I s522 a3)
set_option maxHeartbeats 0 in
lemma s524:SF u_27 3955 12:=pS u_61 u_78 u_1 0x20 0x1f [(u_119,13)] (I s523 a3)
set_option maxHeartbeats 0 in
lemma s525:SF u_16 3955 12:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,13)] (I s524 a3)
set_option maxHeartbeats 0 in
lemma q526:RF u_16 3959 12 [u_12]:=pR u_24 u_49 u_21 0x20 0x20 [(u_106,12)] (I s521 a3)
lemma s527:SF u_16 3959 12:=sSp u_12 3955 s525 q526
set_option maxHeartbeats 0 in
lemma q528:RF u_16 4087 12 [u_3]:=pR u_24 u_49 u_21 0x20 0x20 [(u_42,12)] (I s515 a3)
lemma s529:SF u_16 4087 12:=sSp u_3 3959 s527 q528
set_option maxHeartbeats 0 in
lemma q530:RF u_0 4087 13 [63]:=pR u_13 u_14 u_8 0x20 0x20 [(u_16,13)] (I s529 a3)
lemma s531:SF u_0 4087 13:=sSp 63 4086 (sM 4086 s395) q530
lemma s532:SF 57797509173 4079 8:=tZ (Y 0x4803027846050020901111506968175d04568dc) s200
lemma s533:SF u_96 4079 8:=tZ (Y 0x50c6908117966174508dc) s200
set_option maxHeartbeats 0 in
lemma s534:SF 55629840384 3951 8:=pS 18819842048 36809998336 u_22 0 0 [] a3
lemma s535:SF 905969664 3695 8:=tZ (Y 0x698719758) s251
set_option maxHeartbeats 0 in
lemma s536:SF 654311424 3631 8:=pS 620756992 33554432 7 0 0 [] a3
lemma s537:SF 385875968 2607 8:=tZ (Y 0x75a) s251
set_option maxHeartbeats 0 in
lemma s538:SF u_66 559 9:=pS 620756992 301989888 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q539:RF u_66 2607 9 [u_32]:=pR 620756992 301989888 63 0x20 0x20 [(385875968,9)] (I s537 a3)
lemma s540:SF u_66 2607 9:=sSp u_32 559 s538 q539
set_option maxHeartbeats 0 in
lemma q541:RF u_66 3631 9 [u_19]:=pR 620756992 301989888 63 0x20 0x20 [(654311424,9)] (I s536 a3)
lemma s542:SF u_66 3631 9:=sSp u_19 2607 s540 q541
set_option maxHeartbeats 0 in
lemma q543:RF u_66 3695 9 [u_10]:=pR 620756992 301989888 63 0x20 0x20 [(905969664,9)] (I s535 a3)
lemma s544:SF u_66 3695 9:=sSp u_10 3631 s542 q543
set_option maxHeartbeats 0 in
lemma s545:SF u_39 3695 9:=pS u_109 u_110 u_34 0x20 0x1f [(u_66,10)] (I s544 a3)
set_option maxHeartbeats 0 in
lemma s546:SF u_30 3695 9:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,10)] (I s545 a3)
set_option maxHeartbeats 0 in
lemma q547:RF u_30 3951 9 [u_18]:=pR u_82 u_83 u_15 0x20 0x20 [(55629840384,9)] (I s534 a3)
lemma s548:SF u_30 3951 9:=sSp u_18 3695 s546 q547
set_option maxHeartbeats 0 in
lemma q549:RF u_30 4079 9 [u_3]:=pR u_82 u_83 u_15 0x20 0x20 [(u_96,9)] (I s533 a3)
lemma s550:SF u_30 4079 9:=sSp u_3 3951 s548 q549
lemma s551:SF u_120 4079 9:=tZ (Y 0x48018130278460500104a08b10b15065168a7d68175d02d144a8dc58a) s217
lemma s552:SF u_84 4079 9:=tZ (Y 0x64d68e710751) s464
lemma s553:SF 323747859 4079 6:=tZ (Y 0x7810421841054854c858b08580820b1588d92dc65c) s184
lemma s554:SF u_85 4079 7:=tZ (Y 0x48078118460500404810b50b81314b2166975cb8d94cb2dc65c) s239
lemma s555:SF 50331651 4079 3:=tZ (Y 0x4008810514588d9) s182
lemma s556:SF 285212689 4079 3:=tZ (Y 0x4008841114588dc) s182
lemma s557:SF u_54 4079 3:=tZ (Y 0x7107518d0) s182
set_option maxHeartbeats 0 in
lemma s558:SF u_44 4079 9:=pS 18819842098 36809998337 u_9 u_47 0x25965862 [(323747859,7),(u_85,8),(50331651,4),(285212689,4),(u_54,4)] (I s553 (I s554 (I s555 (I s556 (I s557 a3)))))
lemma s559:SF 22906404864 4079 6:=tZ (Y 0x48050458560c6907113047851444508d0420) s180
lemma s560:SF 23991418902 4079 6:=tZ (Y 0x4078000218410564568870b8c51487c2802222) s184
set_option maxHeartbeats 0 in
lemma s561:SF 25087967255 4079 9:=pS 18341691410 6746275845 u_9 u_46 0x228a2 [(22906404864,7),(23991418902,7),(323747859,7)] (I s559 (I s560 (I s553 a3)))
lemma s562:SF 374865942 4079 6:=tZ (Y 0x407800021841054c550858b80508820b8d915a2dc65c) s184
set_option maxHeartbeats 0 in
lemma s563:SF u_130 4079 8:=pS 1702887458 40837578757 u_9 0x20 0x24 [(50331651,4)] (I s555 a3)
lemma s564:SF 335544340 4079 3:=tZ (Y 0x40288411145a8dc) s182
lemma s565:SF 100663302 4079 3:=tZ (Y 0x8814020420918d945a65a) s182
set_option maxHeartbeats 0 in
lemma s566:SF u_75 4079 11:=pS 18886950962 41106014213 u_6 0x20820820820820820820 0x279e78a3924861861862 [(57797509173,9),(u_30,10),(u_120,10),(u_84,10),(u_44,10),(25087967255,10),(374865942,7),(22906404864,7),(u_85,8),(u_130,9),(335544340,4),(100663302,4),(50331651,4)] (I s532 (I s550 (I s551 (I s552 (I s558 (I s561 (I s562 (I s559 (I s554 (I s563 (I s564 (I s565 (I s555 a3)))))))))))))
set_option maxHeartbeats 0 in
lemma q567:RF u_4 4079 12 [u_12]:=pR u_25 u_35 u_7 0x20 0x20 [(u_75,12)] (I s566 a3)
lemma s568:SF u_4 4079 12:=sSp u_12 4075 s483 q567
set_option maxHeartbeats 0 in
lemma q569:RF u_0 4079 13 [4032]:=pR u_13 u_14 u_8 0x20 0x20 [(u_4,13)] (I s568 a3)
lemma s570:SF u_0 4079 13:=sSp 4032 4077 (sM 4077 s454) q569
lemma s571:SF u_118 4063 8:=tZ (Y 0x70074460500610a14b28c2d01913124164578968d77925925d2) s491
lemma s572:SF u_62 3935 6:=tZ (Y 0x48078118500504814b50c80d21130b34b4578df7cb) s156
lemma s573:SF u_73 3935 7:=tZ (Y 0x48018160478500104a10b14a6567d758b28b89d5cb) s399
set_option maxHeartbeats 0 in
lemma s574:SF 55616679987 3935 9:=pS 18807390258 36809289729 u_23 0x820 0x862 [(u_62,7),(u_73,8)] (I s572 (I s573 a3))
set_option maxHeartbeats 0 in
lemma q575:RF 55616679987 4063 9 [u_3]:=pR 18807390258 36809289729 u_23 0x20 0x20 [(u_118,9)] (I s571 a3)
lemma s576:SF 55616679987 4063 9:=sSp u_3 3935 s574 q575
lemma s577:SF 54774411315 4063 9:=tZ (Y 0x8014480c7cd30e8d08915125d639e) s464
lemma s578:SF u_58 4063 6:=tZ (Y 0x7810421854854c85cb08580820b8df7cb) s184
lemma s579:SF 54774202419 4063 7:=tZ (Y 0x48078160418500504810b5058136962174cb7dd8dd88b74b) s239
lemma s580:SF u_54 4063 3:=tZ (Y 0x710751891) s182
lemma s581:SF 35442130944 4063 3:=tZ (Y 0x4905d189145e) s182
lemma s582:SF u_33 4063 3:=tZ (Y 0x40088515145e) s182
set_option maxHeartbeats 0 in
lemma s583:SF u_44 4063 9:=pS 18819842098 36809998337 u_9 u_47 0x25965862 [(u_58,7),(54774202419,8),(u_54,4),(35442130944,4),(u_33,4)] (I s578 (I s579 (I s580 (I s581 (I s582 a3)))))
lemma s584:SF u_70 4063 8:=tZ (Y 0x30640a44b2862c67127566178978d2796) s491
set_option maxHeartbeats 0 in
lemma s585:SF 55629840384 3935 8:=pS 18819842048 36809998336 u_22 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s586:SF 53687296000 3931 8:=pS 17180000256 36507295744 255 0 0 [] a3
lemma s587:SF 37581107200 3867 8:=tZ (Y 0x40c89e) s586
set_option maxHeartbeats 0 in
lemma s588:SF 20401172480 2843 8:=pS 18253611008 2147561472 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s589:SF u_122 795 9:=pS 18253742080 36507299840 32767 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q590:RF u_122 2843 9 [u_32]:=pR 18253742080 36507299840 32767 0x20 0x20 [(20401172480,9)] (I s588 a3)
lemma s591:SF u_122 2843 9:=sSp u_32 795 s589 q590
set_option maxHeartbeats 0 in
lemma q592:RF u_122 3867 9 [u_19]:=pR 18253742080 36507299840 32767 0x20 0x20 [(37581107200,9)] (I s587 a3)
lemma s593:SF u_122 3867 9:=sSp u_19 2843 s591 q592
set_option maxHeartbeats 0 in
lemma q594:RF u_122 3931 9 [u_10]:=pR 18253742080 36507299840 32767 0x20 0x20 [(53687296000,9)] (I s586 a3)
lemma s595:SF u_122 3931 9:=sSp u_10 3867 s593 q594
set_option maxHeartbeats 0 in
lemma s596:SF 55616679936 3931 9:=pS 18807390208 36809289728 u_17 0x20 0x1f [(u_122,10)] (I s595 a3)
set_option maxHeartbeats 0 in
lemma s597:SF 55630049280 3931 9:=pS 18819973120 36810076160 u_9 0x20 0x1f [(55616679936,10)] (I s596 a3)
set_option maxHeartbeats 0 in
lemma q598:RF 55630049280 3935 9 [u_12]:=pR 18819973120 36810076160 u_9 0x20 0x20 [(55629840384,9)] (I s585 a3)
lemma s599:SF 55630049280 3935 9:=sSp u_12 3931 s597 q598
set_option maxHeartbeats 0 in
lemma q600:RF 55630049280 4063 9 [u_3]:=pR 18819973120 36810076160 u_9 0x20 0x20 [(u_70,9)] (I s584 a3)
lemma s601:SF 55630049280 4063 9:=sSp u_3 3935 s599 q600
lemma s602:SF u_62 4063 6:=tZ (Y 0x78104218530534844b08580820b8df7cb) s184
lemma s603:SF u_29 4063 6:=tZ (Y 0x8010038020540678588b00c8cc30619144b) s185
lemma s604:SF u_41 4063 3:=tZ (Y 0x400445785885) s186
lemma s605:SF u_68 4063 3:=tZ (Y 0x40c89145e) s182
set_option maxHeartbeats 0 in
lemma s606:SF u_123 4063 11:=pS 18819973170 36810076161 u_6 u_125 0x279e79e4921861862 [(u_118,9),(55616679987,10),(54774411315,10),(u_44,10),(55630049280,10),(u_62,7),(u_29,7),(u_41,4),(u_68,4),(u_54,4),(u_33,4)] (I s571 (I s576 (I s577 (I s583 (I s601 (I s602 (I s603 (I s604 (I s605 (I s580 (I s582 a3)))))))))))
set_option maxHeartbeats 0 in
lemma s607:SF 7516221447 3807 7:=pS 1073758210 6442463237 262143 0 0 [] a3
lemma s608:SF 22900985856 3807 7:=tZ (Y 0x40060268570678880b08c14e89138c44c306) s40
lemma s609:SF 25081937943 3807 8:=tZ (Y 0x2802012c21840040846126546967175925d289e81f8df) s143
set_option maxHeartbeats 0 in
lemma s610:SF 25082032151 3807 10:=pS 18337513490 6744518661 u_9 u_46 0x218a2 [(7516221447,8),(22900985856,8),(25081937943,9)] (I s607 (I s608 (I s609 a3)))
lemma s611:SF 59055800375 1759 11:=tZ (Y 0x70068164260474500404289e81f) (sW 1919 s109)
set_option maxHeartbeats 0 in
lemma s612:SF u_120 1759 11:=pS 18874368050 41104179205 u_15 0x20 0x1f [(59055800375,12)] (I s611 a3)
set_option maxHeartbeats 0 in
lemma s613:SF u_103 1759 11:=pS 18874515506 41104257029 u_6 0x20 0x1f [(u_120,12)] (I s612 a3)
set_option maxHeartbeats 0 in
lemma q614:RF u_103 3807 11 [u_32]:=pR 18874515506 41104257029 u_6 0x20 0x20 [(25082032151,11)] (I s610 a3)
lemma s615:SF u_103 3807 11:=sSp u_32 1759 s613 q614
lemma s616:SF u_111 3799 12:=tZ (Y 0x4864c750858a5cb2862c889e8e0) (sW 2013 s58)
set_option maxHeartbeats 0 in
lemma s617:SF u_30 3799 12:=pS u_82 u_83 u_15 0x20 0x1f [(u_111,13)] (I s616 a3)
set_option maxHeartbeats 0 in
lemma s618:SF u_27 3799 12:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,13)] (I s617 a3)
set_option maxHeartbeats 0 in
lemma s619:SF u_4 3799 12:=pS u_25 u_35 u_7 0x20 0x1f [(u_27,13)] (I s618 a3)
set_option maxHeartbeats 0 in
lemma q620:RF u_4 3807 12 [u_5]:=pR u_25 u_35 u_7 0x20 0x20 [(u_103,12)] (I s615 a3)
lemma s621:SF u_4 3807 12:=sSp u_5 3799 s619 q620
set_option maxHeartbeats 0 in
lemma q622:RF u_4 4063 12 [u_18]:=pR u_25 u_35 u_7 0x20 0x20 [(u_123,12)] (I s606 a3)
lemma s623:SF u_4 4063 12:=sSp u_18 3807 s621 q622
set_option maxHeartbeats 0 in
lemma q624:RF u_0 4063 13 [4032]:=pR u_13 u_14 u_8 0x20 0x20 [(u_4,13)] (I s623 a3)
lemma s625:SF u_0 4063 13:=sSp 4032 4061 (sM 4061 s454) q624
lemma s626:SF u_86 4031 8:=tZ (Y 0x44630a40b18a28b8d27968975d849c59d) s200
lemma s627:SF u_114 4031 9:=tZ (Y 0x1802812c23044056808016447c50517128961177584574808c015861e59e) s551
lemma s628:SF u_36 4031 9:=tZ (Y 0x4805025845c514610808a00b8cc88e810791) s190
lemma s629:SF 57797729600 4031 9:=tZ (Y 0x44638840a30b7928148968d77585d2) s230
lemma s630:SF u_102 4031 9:=tZ (Y 0x30638840a44b2c68d2814896797758) s234
lemma s631:SF u_64 4031 9:=tZ (Y 0x44638840a30b8d2814896797758497) s221
lemma s632:SF 39728601408 4031 6:=tZ (Y 0x1802042c51408cc88e390791420) s180
lemma s633:SF 13048896 4031 6:=tZ (Y 0x28030240514644808000b8cb8067882d2216197496597) s184
lemma s634:SF 22554170688 4031 7:=tZ (Y 0x18230448514210808a50b8c888e8105912ca21145e) s194
lemma s635:SF 40359055360 4031 7:=tZ (Y 0x30638844b2c68d2814797758) s239
lemma s636:SF 22906490880 4031 7:=tZ (Y 0x30248450558860a68b2c220e2907118c480588e45038215e09e11e) s194
lemma s637:SF 5368729600 4031 3:=tZ (Y 0x8cc88e31039145e420) s182
lemma s638:SF u_68 4031 3:=tZ (Y 0x8cc31089145e) s182
lemma s639:SF u_57 4031 3:=tZ (Y 0x44640b18b8d2897497) s182
lemma s640:SF 4457536 4031 3:=tZ (Y 0x44640a18a8d2896496) s182
set_option maxHeartbeats 0 in
lemma s641:SF u_42 4031 11:=pS u_24 u_108 u_1 u_20 0x279e79e38e3924861861862 [(u_86,9),(u_114,10),(u_36,10),(57797729600,10),(u_102,10),(u_64,10),(39728601408,7),(13048896,7),(22554170688,8),(40359055360,8),(22906490880,8),(5368729600,4),(u_68,4),(u_57,4),(4457536,4)] (I s626 (I s627 (I s628 (I s629 (I s630 (I s631 (I s632 (I s633 (I s634 (I s635 (I s636 (I s637 (I s638 (I s639 (I s640 a3)))))))))))))))
set_option maxHeartbeats 0 in
lemma s642:SF u_91 3903 11:=pS 18253611008 40802189312 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s643:SF u_66 3887 11:=pS 620756992 301989888 63 0 0 [] a3
lemma s644:SF u_39 3855 12:=tZ (Y 0x60064168270474578c7cd80e8908d114000104208444c30d34e390) (sW 4090 s389)
set_option maxHeartbeats 0 in
lemma q645:RF u_39 3887 12 [u_11]:=pR u_109 u_110 u_34 0x20 0x20 [(u_66,12)] (I s643 a3)
lemma s646:SF u_39 3887 12:=sSp u_11 3855 s644 q645
set_option maxHeartbeats 0 in
lemma q647:RF u_39 3903 12 [u_2]:=pR u_109 u_110 u_34 0x20 0x20 [(u_91,12)] (I s642 a3)
lemma s648:SF u_39 3903 12:=sSp u_2 3887 s646 q647
set_option maxHeartbeats 0 in
lemma s649:SF u_30 3903 12:=pS u_82 u_83 u_15 0x20 0x1f [(u_39,13)] (I s648 a3)
set_option maxHeartbeats 0 in
lemma s650:SF u_27 3903 12:=pS u_61 u_78 u_1 0x20 0x1f [(u_30,13)] (I s649 a3)
set_option maxHeartbeats 0 in
lemma s651:SF u_16 3903 12:=pS u_24 u_49 u_21 0x20 0x1f [(u_27,13)] (I s650 a3)
set_option maxHeartbeats 0 in
lemma q652:RF u_16 4031 12 [u_3]:=pR u_24 u_49 u_21 0x20 0x20 [(u_42,12)] (I s641 a3)
lemma s653:SF u_16 4031 12:=sSp u_3 3903 s651 q652
set_option maxHeartbeats 0 in
lemma q654:RF u_0 4031 13 [63]:=pR u_13 u_14 u_8 0x20 0x20 [(u_16,13)] (I s653 a3)
lemma s655:SF u_0 4031 13:=sSp 63 4030 (sM 4030 s395) q654
lemma s656:SF 7516221895 3967 8:=tZ (Y 0x8038180018440788800c30d78135f) s458
lemma s657:SF 24696157655 2943 9:=tZ (Y 0x801442062ca80c7cd78e8d0411462) s188
set_option maxHeartbeats 0 in
lemma q658:RF 24696157655 3967 9 [u_19]:=pR 18253627730 6442529925 u_9 0x20 0x20 [(7516221895,9)] (I s656 a3)
lemma s659:SF 24696157655 3967 9:=sSp u_19 2943 s657 q658
set_option maxHeartbeats 0 in
lemma s660:SF 5857302 3959 5:=pS 4210706 1646596 u_26 0 0 [] a3
lemma s661:SF 5768598 3959 5:=tZ (Y 0x34738840a) s660
set_option maxHeartbeats 0 in
lemma s662:SF 6125015 3959 9:=pS 4211026 1913989 u_126 0x820 0x8e3 [(5857302,6),(5768598,6)] (I s660 (I s661 a3))
lemma s663:SF 24702185472 3927 10:=tZ (Y 0x3003413824057c08017828c54d25125d6042080162) (sW 4086 s354)
set_option maxHeartbeats 0 in
lemma s664:SF 24702186944 3927 10:=pS 18257822016 6444364928 u_126 0x20 0x1f [(24702185472,11)] (I s663 a3)
set_option maxHeartbeats 0 in
lemma s665:SF 24702186967 3927 10:=pS 18257822034 6444364933 u_59 0x20 0x1f [(24702186944,11)] (I s664 a3)
set_option maxHeartbeats 0 in
lemma q666:RF 24702186967 3959 10 [u_11]:=pR 18257822034 6444364933 u_59 0x20 0x20 [(6125015,10)] (I s662 a3)
lemma s667:SF 24702186967 3959 10:=sSp u_11 3927 s665 q666
set_option maxHeartbeats 0 in
lemma q668:RF 24702186967 3967 10 [u_5]:=pR 18257822034 6444364933 u_59 0x20 0x20 [(24696157655,10)] (I s659 a3)
lemma s669:SF 24702186967 3967 10:=sSp u_5 3959 s667 q668
lemma s670:SF 29127 3967 6:=tZ (Y 0x801412062c780c8cd78e30e34e) s184
set_option maxHeartbeats 0 in
lemma s671:SF 14380470 3967 8:=pS 12730674 1649796 u_23 0 0 [] a3
lemma s672:SF 159744 1919 7:=tZ (Y 0x64c70d60e75130e34e) (sW 1023 s251)
set_option maxHeartbeats 0 in
lemma s673:SF 162240 1919 7:=pS 147776 14464 65535 0x20 0x1f [(159744,8)] (I s672 a3)
set_option maxHeartbeats 0 in
lemma s674:SF 162279 1919 7:=pS 147810 14469 u_22 0x20 0x1f [(162240,8)] (I s673 a3)
set_option maxHeartbeats 0 in
lemma q675:RF 162279 3967 7 [u_32]:=pR 147810 14469 u_22 0x20 0x20 [(29127,7)] (I s670 a3)
lemma s676:SF 162279 3967 7:=sSp u_32 1919 s674 q675
set_option maxHeartbeats 0 in
lemma s677:SF 10385895 3959 8:=pS 8536418 1849477 u_9 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q678:RF 10385895 3967 8 [u_5]:=pR 8536418 1849477 u_9 0x20 0x20 [(162279,8)] (I s676 a3)
lemma s679:SF 10385895 3967 8:=sSp u_5 3959 s677 q678
set_option maxHeartbeats 0 in
lemma s680:SF 6125015 3967 8:=pS 4211026 1913989 u_126 0x20 0x21 [(29127,7)] (I s670 a3)
lemma s681:SF 195 3967 3:=tZ (Y 0x4004418868c7) s182
lemma s682:SF 24582 3967 3:=tZ (Y 0x4414028cd88e04234e) s182
set_option maxHeartbeats 0 in
lemma s683:SF 4981971 3967 5:=pS 4194386 787585 u_26 0 0 [] a3
lemma s684:SF 5857302 3967 5:=tZ (Y 0x8034638740a1c6512) s683
set_option maxHeartbeats 0 in
lemma s685:SF 14646775 3967 10:=pS 12730738 1916037 u_1 u_133 0x9249a6861863 [(29127,7),(14380470,9),(10385895,9),(6125015,9),(195,4),(24582,4),(4981971,6),(5857302,6)] (I s670 (I s671 (I s679 (I s680 (I s681 (I s682 (I s683 (I s684 a3))))))))
lemma s686:SF 41886317031 3967 10:=tZ (Y 0x801442062ca80c7cd78e4508905125d68d0) s669
lemma s687:SF 59070221815 3967 10:=tZ (Y 0x801442062ca78c7cd80e8908d15125d638c450) s685
lemma s688:SF 3221225475 3967 3:=tZ (Y 0x40044189e8df) s182
lemma s689:SF u_58 3967 5:=tZ (Y 0x1445c67877ca8d65861871ca) s683
lemma s690:SF u_101 3967 5:=tZ (Y 0x8034638740a1c67d28138964d2) s683
lemma s691:SF u_62 3967 5:=tZ (Y 0x14430634744a4864c758a7867c78ca) s683
set_option maxHeartbeats 0 in
lemma s692:SF 7 3711 4:=pS 2 5 3 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s693:SF 7516192775 3711 4:=pS 1073741826 6442450949 255 0x20 0x1f [(7,5)] (I s692 a3)
set_option maxHeartbeats 0 in
lemma q694:RF 7516192775 3967 4 [u_18]:=pR 1073741826 6442450949 255 0x20 0x20 [(3221225475,4)] (I s688 a3)
lemma s695:SF 7516192775 3967 4:=sSp u_18 3711 s693 q694
lemma s696:SF 28679 3963 4:=tZ (Y 0x8080c7cd78e30e) s695
lemma s697:SF 7516221440 3931 5:=tZ (Y 0x40c44e89e8e0) (sW 3931 s586)
set_option maxHeartbeats 0 in
lemma s698:SF 7516221447 3931 5:=pS 1073758210 6442463237 262143 0x20 0x1f [(7516221440,6)] (I s697 a3)
set_option maxHeartbeats 0 in
lemma q699:RF 7516221447 3963 5 [u_11]:=pR 1073758210 6442463237 262143 0x20 0x20 [(28679,5)] (I s696 a3)
lemma s700:SF 7516221447 3963 5:=sSp u_11 3931 s698 q699
set_option maxHeartbeats 0 in
lemma q701:RF 7516221447 3967 5 [u_12]:=pR 1073758210 6442463237 262143 0x20 0x20 [(7516192775,5)] (I s695 a3)
lemma s702:SF 7516221447 3967 5:=sSp u_12 3963 s700 q701
set_option maxHeartbeats 0 in
lemma s703:SF 7518056455 3959 6:=pS 1073758210 6444298245 134217727 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q704:RF 7518056455 3967 6 [u_5]:=pR 1073758210 6444298245 134217727 0x20 0x20 [(7516221447,6)] (I s702 a3)
lemma s705:SF 7518056455 3967 6:=sSp u_5 3959 s703 q704
set_option maxHeartbeats 0 in
lemma s706:SF u_28 3967 10:=pS u_72 u_90 u_1 0x20820820820 0x239249249a6 [(24582,4),(3221225475,4),(u_58,6),(5857302,6),(u_101,6),(u_62,6),(7518056455,7)] (I s682 (I s688 (I s689 (I s684 (I s690 (I s691 (I s705 a3)))))))
set_option maxHeartbeats 0 in
lemma s707:SF 10385856 3967 6:=pS 8536384 1849472 u_17 0 0 [] a3
lemma s708:SF 57996435456 3967 6:=tZ (Y 0x4065877c880b88c1cd18e2ce2118d23533144533974975d4) s707
lemma s709:SF 54774411264 3967 6:=tZ (Y 0x4065877887cb48c4cd88e5065d18c63871881cb20b) s707
lemma s710:SF 14380416 3967 6:=tZ (Y 0x2864c75c848650b40c44e586) s707
lemma s711:SF 24696157632 3967 6:=tZ (Y 0x38634744830a28b50b4c75c64904087887c780b886) s707
lemma s712:SF 41876093376 3967 6:=tZ (Y 0x44634738830b7927d38148d75d2) s707
lemma s713:SF 24702092736 3967 6:=tZ (Y 0x2062ca58c78d7ce8115125cc88c38d311) s707
lemma s714:SF 54774205632 3967 6:=tZ (Y 0x5c64c728850848b58c78d7ce8918c820c44d34e) s707
set_option maxHeartbeats 0 in
lemma s715:SF 13048896 4095 5:=pS 12714048 334848 u_26 0 0 [] a3
lemma s716:SF 22554169344 4095 5:=tZ (Y 0x38650a78b28c2d0811412456897592) s715
lemma s717:SF u_100 4095 5:=tZ (Y 0x2062ca50c8108918d248c5d6310) s715
set_option maxHeartbeats 0 in
lemma s718:SF 10119552 3967 4:=pS 8536320 1583232 u_26 0 0 [] a3
lemma s719:SF u_50 4095 5:=tZ (Y 0x5c658820a48b50c79081128c8cc450) s715
lemma s720:SF 20406076608 3967 4:=tZ (Y 0x2062ca48d58e79150d7cd5ce88e391) s718
lemma s721:SF 53700403200 3967 4:=tZ (Y 0x4075887cb1cd88e2cd2113538d4397) s718
lemma s722:SF 5592384 4095 5:=tZ (Y 0x5865c848a20b40c44e2d4) s715
lemma s723:SF 7516221888 3967 4:=tZ (Y 0x44634738818b2cc7937d48175d34d4) s718
lemma s724:SF 39738298368 4095 5:=tZ (Y 0x38650a78b48c5868105d140a8c618b) s715
lemma s725:SF 55834791168 4095 5:=tZ (Y 0x20644630a40b38a5ca48b58680b8868ca) s715
abbrev L726:List (ℕ×ℕ):=[(10385856,7),(57996435456,7),(54774411264,7),(14380416,7),(24696157632,7),(41876093376,7),(24702092736,7),(54774205632,7),(13048896,6),(22554169344,6),(u_100,6),(10119552,5),(u_50,6),(20406076608,5),(53700403200,5),(5592384,6),(7516221888,5),(39738298368,6),(55834791168,6)]
abbrev I726:List J:=j4 u_38 u_53 L726 (B 3967)
lemma hI726:I726=j4 u_38 u_53 L726 (B 3967):=rfl
abbrev f726 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_38 u_53 u_121 u_59 u_67 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r726:List h7:=r5 u_59 u_67 0x249259259649649248e38e38e38e3 10 [] u_38 I726
lemma c726:d0 u_38 u_53 u_121 u_59 u_67 0x249259259649649248e38e38e38e3 10 L726=true:=by decide +kernel
abbrev o726k:List (Bool×h7):=(r726).flatMap (fun s=>p0 u_38 u_59 u_67 9 (true,s))
set_option maxHeartbeats 0 in
lemma o726s_0:((o726k).take 124).all (f726 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o726s_1:(((o726k).drop 124).take 75).all (f726 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o726s_2:(((o726k).drop 199).take 11).all (f726 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o726s_3:(((o726k).drop 210).take 12).all (f726 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o726s_d4:((o726k).drop 222).all (f726 9)=true:=by decide +kernel
lemma o726s:(o726k).all (f726 9)=true:=I9 o726s_0 (n7 o726s_1 (n7 o726s_2 (n7 o726s_3 o726s_d4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o726:(r726).all (fun s=>!j8 u_38 u_53 u_121 u_59 u_67 10 true s.ls s.pz s.ws)=true:=P9 u_38 u_53 u_121 u_59 u_67 7 r726 (by decide +kernel) o726s
lemma s726:SF u_38 3967 10:=pSL hI726 c726 (I s707 (I s708 (I s709 (I s710 (I s711 (I s712 (I s713 (I s714 (I (sM 3967 s715) (I (sM 3967 s716) (I (sM 3967 s717) (I s718 (I (sM 3967 s719) (I s720 (I s721 (I (sM 3967 s722) (I s723 (I (sM 3967 s724) (I (sM 3967 s725) a3))))))))))))))))))) o726
lemma s727:SF 7516193223 3967 6:=tZ (Y 0x1412c78df) s184
lemma s728:SF 54774205683 3967 8:=tZ (Y 0x801442062ca48d78e7d089150d8cd5d6350) s671
set_option maxHeartbeats 0 in
lemma s729:SF 57982283190 3967 8:=pS 17180016946 40802266244 u_9 0x20 0x24 [(24582,4)] (I s682 a3)
lemma s730:SF 54761045235 3967 8:=tZ (Y 0x801442062ca80c7cd30e8d089139e) s729
lemma s731:SF 390 3967 3:=tZ (Y 0x4414028c78880421c8) s182
lemma s732:SF 9177315 3967 5:=tZ (Y 0x1442ca5d6) s683
abbrev L733:List (ℕ×ℕ):=[(7516221895,9),(24702186967,11),(14646775,11),(41886317031,11),(59070221815,11),(u_28,11),(u_38,11),(7516193223,7),(14380470,9),(54774205683,9),(57982283190,9),(54761045235,9),(390,4),(24582,4),(3221225475,4),(195,4),(9177315,6)]
def I733:List J:=[⟨55,0x3ffffffc00000000003fff,0x602030180c040404000000000800004104cc3,0x3ffffffc0000000000333c,0x602030180c040407ffffffc0080000410733c,0x602030180c040404000000000800004104000,0x1000000000,0,0x1000000000,0x1041041041041040041041041⟩,⟨3520,0x3fffc000000000000003ffc000,0x181c0c060303800000300c0c20042100e39104,0x3fffc0000000000000031c4000,0x181c0c060303bfffc0300c0c200421031c5104,0x181c0c060303800000300c0c20042100001104,0x1040000000000040000000,0,0x1040000000000040000000,0x1040001041041041001041041⟩,⟨225280,0x7fffc0000000000000001ffc000000,0x606070180000038181c0303041004e38040208,0x7fffc00000000000000011c4000000,0x606070187fffc38181c03030410051c4040208,0x606070180000038181c0303041004000040208,0x1041001000040040001000000,0,0x1041001000040040001000000,0x40041001001040041041⟩,⟨u_65,0x1ffff8000000000000000007fe000000000,0x3818000001c0c0c060e01c0c0023b8041080010,0x1ffff800000000000000000446000000000,0x38181ffff9c0c0c060e01c0c002446041080010,0x3818000001c0c0c060e01c0c002000041080010,0x41041041000040000000001,0,0x41041041000040000000001,0x1000000000041001041041040⟩,⟨u_91,0x3fffe00000000000000000003ff800000000000,0x180e060303038300e03039c401082002020,0x3fffe0000000000000000000063800000000000,0x3ffff80e060303038300e030063c01082002020,0x180e060303038300e030000401082002020,0x1040041000001000000001000,0,0x1040041000001000000001000,0x1000041040041041040041⟩,⟨1074008129,0x1fe00000000003fc00000001f8000000fc000,0xa2001108844444c002405050038882080c4441,0x1fe00000000003fc00000001c000000038000,0xa3fe1108844444ffc24050501c088208038441,0xa2001108844444c00240505000088208000441,0x41001001000000000000,0,0x41001001000000000000,0x1041000040040041041041041⟩,⟨4296032516,0x3fffc000000000000000fff00000,0x2050302415080001468050181082200c7100882,0x3fffc00000000000000038e00000,0x20503024150bfffd46805018108220038e00882,0x205030241508000146805018108220000000882,0x1041000040040000000000000,0,0x1041000040040000000000000,0x41001001041041041041⟩,⟨17184130064,0x3fe0000ff80000000000ffc03e003e0000003c0,0x484800020102010120002460006820410300,0x3fe0000ff80000000000ffc03800380000000c0,0x3fe4848ff82010201012ffc27800388204100c0,0x484800020102010120002400000820410000,0x1041041000000040000040001,0,0x1041041000000040000040001,0x41041001041001040⟩,⟨34368260128,0x1ff007fc000003ff00000007c1f00003c00,0x101000840022202000080a0a10441100823000,0x1ff007fc000003ff0000000380e00000c00,0x1011ff847fe220203ff80a0a10380e00820c00,0x101000840022202000080a0a10000000820000,0x41041000000040000000041,0,0x41041000000040000000041,0x1000000041041001041041000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI733:I733=j4 u_37 u_77 L733 (B 3967):=by rfl
abbrev f733 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_37 u_77 u_95 u_21 u_135 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r733:List h7:=r5 u_21 u_135 0x26a28a288e38e3961861861863 12 [] u_37 I733
lemma c733:d0 u_37 u_77 u_95 u_21 u_135 0x26a28a288e38e3961861861863 12 L733=true:=by decide +kernel
abbrev o733k:List (Bool×h7):=(r733).flatMap (fun s=>p0 u_37 u_21 u_135 11 (true,s))
set_option maxHeartbeats 0 in
lemma o733s_0:((o733k).take 40).all (f733 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o733s_1:(((o733k).drop 40).take 13).all (f733 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o733s_2:(((o733k).drop 53).take 17).all (f733 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o733s_3:(((o733k).drop 70).take 8).all (f733 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o733s_4:(((o733k).drop 78).take 11).all (f733 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o733s_d5:((o733k).drop 89).all (f733 11)=true:=by decide +kernel
lemma o733s:(o733k).all (f733 11)=true:=I9 o733s_0 (n7 o733s_1 (n7 o733s_2 (n7 o733s_3 (n7 o733s_4 o733s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o733:(r733).all (fun s=>!j8 u_37 u_77 u_95 u_21 u_135 12 true s.ls s.pz s.ws)=true:=P9 u_37 u_77 u_95 u_21 u_135 9 r733 (by decide +kernel) o733s
lemma s733:SF u_37 3967 12:=pSL hI733 c733 (I s656 (I s669 (I s685 (I s686 (I s687 (I s706 (I s726 (I s727 (I s671 (I s728 (I s729 (I s730 (I s731 (I s682 (I s688 (I s681 (I s732 a3))))))))))))))))) o733
set_option maxHeartbeats 0 in
lemma q734:RF u_0 3967 13 [u_2]:=pR u_13 u_14 u_8 0x20 0x20 [(u_37,13)] (I s733 a3)
lemma s735:SF u_0 3967 13:=sSp u_2 3951 (sM 3951 s570) q734
lemma s736:SF u_88 3839 10:=tZ (Y 0x1007810021826052827c70481c264b8130942166974c58cb1572dc516) s352
lemma s737:SF 23991418902 3807 6:=tZ (Y 0x2012c21840440846526947175125d27de81e8de7a2) s156
set_option maxHeartbeats 0 in
lemma s738:SF u_84 3807 9:=pS 17796431922 41105752068 u_23 0x20 0x22 [(23991418902,7)] (I s737 a3)
lemma s739:SF u_100 3807 6:=tZ (Y 0x2865c848650b58689e8e0) s156
lemma s740:SF 55834578228 3807 6:=tZ (Y 0x2c21842050845c548a50410a14a89e8e0) s156
set_option maxHeartbeats 0 in
lemma s741:SF 57996217782 3807 9:=pS 17192452402 40803765380 u_9 0x820 0x8a2 [(u_100,7),(55834578228,7)] (I s739 (I s740 a3))
lemma s742:SF 58888031670 3807 9:=tZ (Y 0x14058170288050768808a80b1d22132922c17584996130197938d34df641) s561
lemma s743:SF 56706993408 3807 6:=tZ (Y 0x2002816857067475c04814cb80188b8c00060472c7187) s46
lemma s744:SF 41439725990 3807 7:=tZ (Y 0x5c12c244504648718830214d64e68d7477d38148c850e20d387) s436
lemma s745:SF u_132 3807 3:=tZ (Y 0x2065c648a28b80b886) s47
set_option maxHeartbeats 0 in
lemma s746:SF u_128 3807 11:=pS 17796432178 41105755268 u_1 0x20820820820820 0x278e4924921861 [(u_84,10),(57996217782,10),(58888031670,10),(55834578228,7),(23991418902,7),(56706993408,7),(u_100,7),(41439725990,8),(u_132,4)] (I s738 (I s741 (I s742 (I s740 (I s737 (I s743 (I s739 (I s744 (I s745 a3)))))))))
set_option maxHeartbeats 0 in
lemma q747:RF u_128 3839 11 [u_11]:=pR 17796432178 41105755268 u_1 0x20 0x20 [(u_88,11)] (I s736 a3)
lemma s748:SF u_128 3839 11:=sSp u_11 3807 s746 q747
lemma s749:SF u_106 3775 12:=tZ (Y 0x44634738840a30b18b8d27d3814896797758) (sW 1791 s172)
set_option maxHeartbeats 0 in
lemma s750:SF u_40 3775 12:=pS u_104 u_105 u_7 0x20 0x1f [(u_106,13)] (I s749 a3)
set_option maxHeartbeats 0 in
lemma q751:RF u_40 3839 12 [u_10]:=pR u_104 u_105 u_7 0x20 0x20 [(u_128,12)] (I s748 a3)
lemma s752:SF u_40 3839 12:=sSp u_10 3775 s750 q751
set_option maxHeartbeats 0 in
lemma q753:RF u_0 3839 13 [u_12]:=pR u_13 u_14 u_8 0x20 0x20 [(u_40,13)] (I s752 a3)
lemma s754:SF u_0 3839 13:=sSp u_12 3835 (sM 3835 s487) q753
lemma s755:SF u_56 3071 6:=tZ (Y 0x8014438c78c8d089180c) s180
lemma s756:SF 24696156183 3071 7:=tZ (Y 0x8014480c7cd78e8d0411462) s181
lemma s757:SF u_41 3071 3:=tZ (Y 0x4004458c0785885) s186
set_option maxHeartbeats 0 in
lemma s758:SF u_60 3071 9:=pS 18253758514 40802267141 u_15 u_46 0x25862 [(u_56,7),(24696156183,8),(u_41,4)] (I s755 (I s756 (I s757 a3)))
lemma s759:SF 56908537205 3071 9:=tZ (Y 0x4003024443858867888ca80b2821852c0204012094116157) s235
lemma s760:SF 57982283190 3071 9:=tZ (Y 0x801442062ca38c7cd78c8d089180c) s193
lemma s761:SF 24696157655 3071 9:=tZ (Y 0x801442062ca80c7cd78e8d0411462) s188
lemma s762:SF 55834791168 3071 6:=tZ (Y 0x2803824054467888c080b1822c5202882005142) s184
lemma s763:SF 22548579669 3071 6:=tZ (Y 0x4003024440858867888ca185200284100020) s180
lemma s764:SF 87381 3071 6:=tZ (Y 0x801442062ca80c78e8d030e) s184
lemma s765:SF 52613553265 3071 7:=tZ (Y 0x801442062ca80c30e8d089139e) s194
lemma s766:SF 1300 3071 3:=tZ (Y 0x4024448888ca) s182
lemma s767:SF 81940 3071 3:=tZ (Y 0x40244488e8c208410e) s182
lemma s768:SF 1105 3071 3:=tZ (Y 0x4004448868ca) s182
lemma s769:SF u_132 3071 3:=tZ (Y 0x8888ca210291420460) s182
abbrev L770:List (ℕ×ℕ):=[(u_60,10),(56908537205,10),(57982283190,10),(24696157655,10),(55834791168,7),(22548579669,7),(87381,7),(u_56,7),(24696156183,8),(52613553265,8),(1300,4),(u_41,4),(81940,4),(1105,4),(u_132,4)]
abbrev I770:List J:=j4 u_31 u_63 L770 (B 3071)
lemma hI770:I770=j4 u_31 u_63 L770 (B 3071):=rfl
abbrev f770 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_31 u_63 u_112 u_1 u_20 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r770:List h7:=r5 u_1 u_20 0x279e79e78e3924924861861 11 [] u_31 I770
lemma c770:d0 u_31 u_63 u_112 u_1 u_20 0x279e79e78e3924924861861 11 L770=true:=by decide +kernel
abbrev o770k:List (Bool×h7):=(r770).flatMap (fun s=>p0 u_31 u_1 u_20 10 (true,s))
set_option maxHeartbeats 0 in
lemma o770s_0:((o770k).take 44).all (f770 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o770s_1:(((o770k).drop 44).take 29).all (f770 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o770s_2:(((o770k).drop 73).take 20).all (f770 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o770s_d3:((o770k).drop 93).all (f770 10)=true:=by decide +kernel
lemma o770s:(o770k).all (f770 10)=true:=I9 o770s_0 (n7 o770s_1 (n7 o770s_2 o770s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o770:(r770).all (fun s=>!j8 u_31 u_63 u_112 u_1 u_20 11 true s.ls s.pz s.ws)=true:=P9 u_31 u_63 u_112 u_1 u_20 8 r770 (by decide +kernel) o770s
lemma s770:SF u_31 3071 11:=pSL hI770 c770 (I s758 (I s759 (I s760 (I s761 (I s762 (I s763 (I s764 (I s755 (I s756 (I s765 (I s766 (I s757 (I s767 (I s768 (I s769 a3))))))))))))))) o770
lemma s771:SF 5592384 3063 7:=tZ (Y 0x8867888ca20b28c18e2d0391412314456516) s81
lemma s772:SF 52626398272 3063 8:=tZ (Y 0x1802822c448578000230480458e0903918c51514578905c4110) s23
lemma s773:SF u_97 3063 8:=tZ (Y 0x4805025845c580c78e8d0891080144) s23
set_option maxHeartbeats 0 in
lemma s774:SF u_36 3063 10:=pS u_53 38656089088 u_23 u_46 0x21862 [(5592384,8),(52626398272,9),(u_97,9)] (I s771 (I s772 (I s773 a3)))
set_option maxHeartbeats 0 in
lemma s775:SF u_91 2943 11:=pS 18253611008 40802189312 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s776:SF u_111 2935 11:=pS 18266193920 40804024320 16777215 0x20 0x1f [(u_91,12)] (I (sM 2935 s775) a3)
set_option maxHeartbeats 0 in
lemma s777:SF u_119 2935 11:=pS 18266341376 40804102144 u_89 0x20 0x1f [(u_111,12)] (I s776 a3)
set_option maxHeartbeats 0 in
lemma s778:SF u_38 2935 11:=pS u_53 u_121 u_59 0x20 0x1f [(u_119,12)] (I s777 a3)
set_option maxHeartbeats 0 in
lemma q779:RF u_38 3063 11 [u_3]:=pR u_53 u_121 u_59 0x20 0x20 [(u_36,11)] (I s774 a3)
lemma s780:SF u_38 3063 11:=sSp u_3 2935 s778 q779
lemma s781:SF 14417975 3062 12:=tZ (Y 0x64060170274468500c04d08e110151352313414456397516597) (sW 2027 s89)
set_option maxHeartbeats 0 in
lemma s782:SF u_124 3062 12:=pS 18266193970 40804024325 u_15 0x20 0x1f [(14417975,13)] (I s781 a3)
set_option maxHeartbeats 0 in
lemma s783:SF u_28 3062 12:=pS u_72 u_90 u_1 0x20 0x1f [(u_124,13)] (I s782 a3)
set_option maxHeartbeats 0 in
lemma s784:SF u_37 3062 12:=pS u_77 u_95 u_21 0x20 0x1f [(u_28,13)] (I s783 a3)
set_option maxHeartbeats 0 in
lemma q785:RF u_37 3063 12 [63]:=pR u_77 u_95 u_21 0x20 0x20 [(u_38,12)] (I s780 a3)
lemma s786:SF u_37 3063 12:=sSp 63 3062 s784 q785
set_option maxHeartbeats 0 in
lemma q787:RF u_37 3071 12 [u_5]:=pR u_77 u_95 u_21 0x20 0x20 [(u_31,12)] (I s770 a3)
lemma s788:SF u_37 3071 12:=sSp u_5 3063 s786 q787
set_option maxHeartbeats 0 in
lemma q789:RF u_0 3071 13 [u_2]:=pR u_13 u_14 u_8 0x20 0x20 [(u_37,13)] (I s788 a3)
lemma s790:SF u_0 3071 13:=sSp u_2 3055 (sM 3055 s570) q789
set_option maxHeartbeats 0 in
lemma s791:SF u_56 4095 5:=pS 17180016688 38654771204 u_26 0 0 [] a3
lemma s792:SF u_29 4095 5:=tZ (Y 0x8014480c30e8d089139e) s791
set_option maxHeartbeats 0 in
lemma s793:SF 56908533813 4095 7:=pS 18253758512 38654775301 u_22 0x820 0x861 [(u_56,6),(u_29,6)] (I s791 (I s792 a3))
lemma s794:SF 52613553265 4095 7:=tZ (Y 0x40018288538208a80b791) s793
lemma s795:SF 39728601445 4095 7:=tZ (Y 0x3000021847854441488cb40210e20288e3820a02e0) s793
lemma s796:SF 22548665685 4095 7:=tZ (Y 0x3027841854488ca810) s793
lemma s797:SF 56908537152 4095 7:=tZ (Y 0x1802022842c510014240c44e89e8e0) s793
lemma s798:SF 220533 4095 7:=tZ (Y 0x30040238444578688880a8cb20a) s793
lemma s799:SF 55834791220 4095 7:=tZ (Y 0x20040288410538080a08b28c4408cb1402de780) s793
lemma s800:SF u_43 4095 7:=tZ (Y 0x4003024443858867888ca80b1822052802c4105005142) s793
set_option maxHeartbeats 0 in
lemma s801:SF 56908537205 4095 9:=pS 18253758832 38654778373 u_23 u_133 0x861861861861 [(56908533813,8),(52613553265,8),(39728601445,8),(22548665685,8),(56908537152,8),(220533,8),(55834791220,8),(u_43,8)] (I s793 (I s794 (I s795 (I s796 (I s797 (I s798 (I s799 (I s800 a3))))))))
lemma s802:SF u_36 4095 9:=tZ (Y 0x4805025845c510614800a08b40c44e89e8e0) s801
lemma s803:SF 4981971 4095 5:=tZ (Y 0x4805815c42872c700704c1101d1311413) s715
lemma s804:SF 822086769 4095 5:=tZ (Y 0x40000238444588680a8cb1842822c511809c15d61c) s791
lemma s805:SF 587204835 4095 5:=tZ (Y 0x4003810020444458868078cb1841c22c511809915d619) s791
lemma s806:SF u_81 4095 5:=tZ (Y 0x1822842c58828048c548e5905d140e11809c15d) s791
lemma s807:SF 323747859 4095 5:=tZ (Y 0x4805815c400604a10b4cc61065130640644a70b) s715
set_option maxHeartbeats 0 in
lemma s808:SF u_99 4095 8:=pS 566231154 302779521 u_23 u_47 0x228a28a2 [(4981971,6),(822086769,6),(587204835,6),(u_81,6),(323747859,6)] (I s803 (I s804 (I s805 (I s806 (I s807 a3)))))
set_option maxHeartbeats 0 in
lemma s809:SF 53448278016 4095 5:=pS 18819842048 34628435968 262143 0 0 [] a3
lemma s810:SF u_58 4095 5:=tZ (Y 0x4805815c500604a14b4cc7907d13064068ca44b28b) s715
set_option maxHeartbeats 0 in
lemma s811:SF u_44 4095 8:=pS 18819842098 36809998337 u_9 u_46 0x228a2 [(323747859,6),(53448278016,6),(u_58,6)] (I s807 (I s809 (I s810 a3)))
lemma s812:SF 54774205683 4095 8:=tZ (Y 0x1442ca5d67987d989c8dd75c) s808
lemma s813:SF 53435433009 4095 5:=tZ (Y 0x4805845c5) s809
lemma s814:SF 20401095891 4095 5:=tZ (Y 0x4003810024440458868078ca1851c228411e09f79f) s791
lemma s815:SF 52613352561 4095 5:=tZ (Y 0x4000024443858868ca80b1852822c411e) s791
lemma s816:SF 52626197568 4095 5:=tZ (Y 0x1822842c58828c480548e5905d140e44e11e785142) s791
lemma s817:SF 9177315 4095 5:=tZ (Y 0x4805815c528700704c1501d13114134d1) s715
lemma s818:SF u_98 3967 6:=tZ (Y 0x5c64c728848850b58c60d64e7112c874818c20c44d34e30e) s707
set_option maxHeartbeats 0 in
lemma q819:RF u_98 4095 6 [u_3]:=pR 566231104 302779520 u_17 0x20 0x20 [(u_81,6)] (I s806 a3)
lemma s820:SF u_98 4095 6:=sSp u_3 3967 s818 q819
abbrev L821:List (ℕ×ℕ):=[(u_99,9),(u_44,9),(54774205683,9),(53435433009,6),(u_81,6),(822086769,6),(587204835,6),(20401095891,6),(52613352561,6),(u_58,6),(52626197568,6),(323747859,6),(9177315,6),(53448278016,6),(4981971,6),(u_98,7)]
def I821:List J:=[⟨51,0x7ffff00000007ff,0x400400410000000101000921,0x7ffff00000006de,0x4004004107ffff0101000ede,0x400400410000000101000800,0x40040001000000001000000,0,0x40040001000000001000000,0x1001040041041040041041⟩,⟨3264,0xf80000000000f800,0x1871871860030631010117242,0xf800000000008800,0x187187186f830631010118a42,0x1871871860030631010110242,0x40040040000000040040,0,0x40040040000000040040,0x41001001001041041001001⟩,⟨13369344,0xfff0000000000ff0000,0x60860800008c1840202668004,0xfff0000000000990000,0x608608fff08c1840202998004,0x60860800008c1840202008004,0x1041040040000,0,0x1041040040000,0x41041041040000001001041⟩,⟨855638016,0xfff00000000000ff000000,0x830000608330208206c080088,0xfff0000000000093000000,0x830fff6083302082093080088,0x8300006083302082000080088,0x1001001041040000001000,0,0x1001001041040000001000,0x40040040000001041040041⟩,⟨54760833024,0xfff000000000000ff00000000,0x830830c40c10cc80800410,0xfff0000000000003300000000,0xfff830830c40c103380800410,0x830830c40c100080800410,0x41001040000001041000001,0,0x41001040000001041000001,0x40001041040000041040⟩,⟨1090781249,0x3f03f000f800000f0f00f800,0x2402400410040840303228921,0x3f03f000f800000c0c007000,0x27f27f041f840840c0c227121,0x2402400410040840000220121,0,0,0,0x41041041041041041041041⟩,⟨2181562498,0x1f000000001f,0xc99c99a9a5d9720442444101e,0x1f0000000001,0xc99c99a9a5d973f4424441001,0xc99c99a9a5d97204424441000,0x40001001000041040000,0,0x40001001000041040000,0x41001040040041000001041⟩,⟨17452499984,0xfc000003f000fe0f0000f00e0,0x2210250022200930480920c0,0xfc000003f000fe0c000060020,0xfe210253f222fe9c048062020,0x221025002220090048002000,0x1000040001000000000,0,0x1000040001000000000,0x41040041001040041041041⟩,⟨34904999968,0xfc0fc007f00000f0f00700,0x1040240248008528890904600,0xfc0fc007f0000060600100,0x104fe4fe487f8528860604100,0x1040240248008528800004000,0x1000040000040000000000,0,0x1000040000040000000000,0x40041001041001041041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI821:I821=j4 u_45 u_116 L821 (B 4095):=by rfl
abbrev f821 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_45 u_116 u_127 u_6 u_131 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r821:List h7:=r5 u_6 u_131 0x8e4924924924924924921861 10 [] u_45 I821
lemma c821:d0 u_45 u_116 u_127 u_6 u_131 0x8e4924924924924924921861 10 L821=true:=by decide +kernel
abbrev o821k:List (Bool×h7):=(r821).flatMap (fun s=>p0 u_45 u_6 u_131 9 (true,s))
set_option maxHeartbeats 0 in
lemma o821s_0:((o821k).take 208).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_1:(((o821k).drop 208).take 184).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_2:(((o821k).drop 392).take 134).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_3:(((o821k).drop 526).take 142).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_4:(((o821k).drop 668).take 128).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_5:(((o821k).drop 796).take 105).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_6:(((o821k).drop 901).take 20).all (f821 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o821s_d7:((o821k).drop 921).all (f821 9)=true:=by decide +kernel
lemma o821s:(o821k).all (f821 9)=true:=I9 o821s_0 (n7 o821s_1 (n7 o821s_2 (n7 o821s_3 (n7 o821s_4 (n7 o821s_5 (n7 o821s_6 o821s_d7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o821:(r821).all (fun s=>!j8 u_45 u_116 u_127 u_6 u_131 10 true s.ls s.pz s.ws)=true:=P9 u_45 u_116 u_127 u_6 u_131 7 r821 (by decide +kernel) o821s
lemma s821:SF u_45 4095 10:=pSL hI821 c821 (I s808 (I s811 (I s812 (I s813 (I s806 (I s804 (I s805 (I s814 (I s815 (I s810 (I s816 (I s807 (I s817 (I s809 (I s803 (I s820 a3)))))))))))))))) o821
set_option maxHeartbeats 0 in
lemma q822:RF u_38 4095 10 [u_3]:=pR u_53 u_121 u_59 0x20 0x20 [(u_36,10)] (I s802 a3)
lemma s823:SF u_38 4095 10:=sSp u_3 3967 s726 q822
lemma s824:SF 40349356069 4079 7:=tZ (Y 0x4803026055020106910901507968175d08dc) s226
set_option maxHeartbeats 0 in
lemma s825:SF 620759360 4077 8:=pS 620757312 2048 31 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s826:SF 40349206848 4077 8:=pS 1694499136 38654707712 262143 0x20 0x1f [(620759360,9)] (I s825 a3)
set_option maxHeartbeats 0 in
lemma s827:SF 40349358400 4077 8:=pS 1694646592 38654711808 4294967295 0x20 0x1f [(40349206848,9)] (I s826 a3)
set_option maxHeartbeats 0 in
lemma s828:SF 40349358437 4077 8:=pS 1694646624 38654711813 u_89 0x20 0x1f [(40349358400,9)] (I s827 a3)
set_option maxHeartbeats 0 in
lemma q829:RF 40349358437 4079 8 [4032]:=pR 1694646624 38654711813 u_89 0x20 0x20 [(40349356069,8)] (I s824 a3)
lemma s830:SF 40349358437 4079 8:=sSp 4032 4077 s828 q829
set_option maxHeartbeats 0 in
lemma q831:RF 40349358437 4095 8 [u_2]:=pR 1694646624 38654711813 u_89 0x20 0x20 [(39728601445,8)] (I s795 a3)
lemma s832:SF 40349358437 4095 8:=sSp u_2 4079 s830 q831
lemma s833:SF 162279 4095 7:=tZ (Y 0x3003814020444457868078888cb08d18d1cd20d2cd) s793
set_option maxHeartbeats 0 in
lemma s834:SF 654473703 4079 8:=pS 620904802 33568901 u_9 0x20 0x24 [(50331651,4)] (I s555 a3)
set_option maxHeartbeats 0 in
lemma q835:RF 654473703 4095 8 [u_2]:=pR 620904802 33568901 u_9 0x20 0x20 [(162279,8)] (I s833 a3)
lemma s836:SF 654473703 4095 8:=sSp u_2 4079 s834 q835
lemma s837:SF 41876093415 4063 8:=tZ (Y 0x803818001442041064078862ca00c30d78144718735f8c7) (sW 3967 s659)
set_option maxHeartbeats 0 in
lemma q838:RF 41876093415 4095 8 [u_11]:=pR 1073889634 40802203781 u_9 0x20 0x20 [(162279,8)] (I s833 a3)
lemma s839:SF 41876093415 4095 8:=sSp u_11 4063 s837 q838
lemma s840:SF u_129 4095 8:=tZ (Y 0x18148208460510128758820770b6817937c78172d95c18d9053) s808
lemma s841:SF 29127 4095 5:=tZ (Y 0x2801812c25814875c804240c30d44e08d1ce20e) s715
lemma s842:SF u_55 4095 5:=tZ (Y 0x2c02821855c558800248208c15021178c8118d044c40c) s715
lemma s843:SF u_62 4095 5:=tZ (Y 0x4805815c500604a14b40d7867ca8cb) s715
lemma s844:SF 39728599077 4095 5:=tZ (Y 0x30040244500608a14b48658e38a5cb78680a8cb) s715
lemma s845:SF 39728601408 4095 5:=tZ (Y 0x1822042c510214240c44e89e8e0) s791
lemma s846:SF 7633633287 4095 5:=tZ (Y 0x2c018128200104260c6506917927d68175cc490591450310) s715
lemma s847:SF u_74 4095 5:=tZ (Y 0x40038100204444560464274589e81f79f) s791
lemma s848:SF 117469191 4095 5:=tZ (Y 0x2801812c200140c30d44e612656697592) s715
lemma s849:SF 637536678 4095 5:=tZ (Y 0x3814020444458078888cb1c42022c509911a15d65a) s791
lemma s850:SF 158118 4095 5:=tZ (Y 0x3814020444458078888cb08d1cd20d2cd) s791
lemma s851:SF 153957 4095 5:=tZ (Y 0x8008c200488538644840b08c14618b108) s791
set_option maxHeartbeats 0 in
lemma s852:SF 40349358400 4079 6:=pS 1694646592 38654711808 4294967295 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q853:RF 40349358400 4095 6 [u_2]:=pR 1694646592 38654711808 4294967295 0x20 0x20 [(39728601408,6)] (I s845 a3)
lemma s854:SF 40349358400 4095 6:=sSp u_2 4079 s852 q853
lemma s855:SF 145635 4093 6:=tZ (Y 0x7810421858c71c808c80d211) s184
set_option maxHeartbeats 0 in
lemma s856:SF 37581109475 4093 6:=pS 1073872994 36507236481 u_17 0x20 0x1f [(145635,7)] (I s855 a3)
set_option maxHeartbeats 0 in
lemma q857:RF 37581109475 4095 6 [4032]:=pR 1073872994 36507236481 u_17 0x20 0x20 [(u_62,6)] (I s843 a3)
lemma s858:SF 37581109475 4095 6:=sSp 4032 4093 s856 q857
abbrev L859:List (ℕ×ℕ):=[(39728601445,8),(40349358437,9),(654473703,9),(41876093415,9),(u_129,9),(29127,6),(u_55,6),(u_62,6),(39728599077,6),(39728601408,6),(7633633287,6),(u_74,6),(117469191,6),(637536678,6),(587204835,6),(158118,6),(153957,6),(40349358400,7),(37581109475,7)]
abbrev I859:List J:=j4 u_92 1694646626 L859 (B 4095)
lemma hI859:I859=j4 u_92 1694646626 L859 (B 4095):=rfl
abbrev f859 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_92 1694646626 40835758213 u_6 u_67 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r859:List h7:=r5 u_6 u_67 0x238e4924924924924924921861862 10 [] u_92 I859
lemma c859:d0 u_92 1694646626 40835758213 u_6 u_67 0x238e4924924924924924921861862 10 L859=true:=by decide +kernel
abbrev o859k:List (Bool×h7):=(r859).flatMap (fun s=>p0 u_92 u_6 u_67 9 (true,s))
set_option maxHeartbeats 0 in
lemma o859s_0:((o859k).take 226).all (f859 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s_1:(((o859k).drop 226).take 159).all (f859 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s_2:(((o859k).drop 385).take 124).all (f859 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s_3:(((o859k).drop 509).take 223).all (f859 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s_d4:((o859k).drop 732).all (f859 9)=true:=by decide +kernel
lemma o859s:(o859k).all (f859 9)=true:=I9 o859s_0 (n7 o859s_1 (n7 o859s_2 (n7 o859s_3 o859s_d4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o859:(r859).all (fun s=>!j8 u_92 1694646626 40835758213 u_6 u_67 10 true s.ls s.pz s.ws)=true:=P9 u_92 1694646626 40835758213 u_6 u_67 7 r859 (by decide +kernel) o859s
lemma s859:SF u_92 4095 10:=pSL hI859 c859 (I s795 (I s832 (I s836 (I s839 (I s840 (I s841 (I s842 (I s843 (I s844 (I s845 (I s846 (I s847 (I s848 (I s849 (I s805 (I s850 (I s851 (I s854 (I s858 a3))))))))))))))))))) o859
lemma s860:SF u_97 4095 7:=tZ (Y u_79) s793
lemma s861:SF 22906490880 4095 7:=tZ (Y 0x48050258460500c78e31069109081038410589141c8dc) s793
set_option maxHeartbeats 0 in
lemma s862:SF u_102 4079 8:=pS u_61 38924521472 u_9 0x20 0x1f [(u_96,9)] (I s533 a3)
set_option maxHeartbeats 0 in
lemma q863:RF u_102 4095 8 [u_2]:=pR u_61 38924521472 u_9 0x20 0x20 [(u_97,8)] (I s860 a3)
lemma s864:SF u_102 4095 8:=sSp u_2 4079 s862 q863
lemma s865:SF 57797726261 4095 8:=tZ (Y u_79) s864
lemma s866:SF 25082032151 4095 8:=tZ (Y 0x8014440660764868b80c7cd78e8c671120718b2d1462) s839
lemma s867:SF 25081937943 4095 7:=tZ (Y 0x4003813024440456026456807048828057808c410009f00515f) s793
lemma s868:SF 25087967255 4087 8:=tZ (Y 0x4008812820054874c850258b60d64e6857113477c81c204b38280220509145e8c52de15e) s729
set_option maxHeartbeats 0 in
lemma q869:RF 25087967255 4095 8 [u_5]:=pR 18341691410 6746275845 u_9 0x20 0x20 [(25081937943,8)] (I s867 a3)
lemma s870:SF 25087967255 4095 8:=sSp u_5 4087 s868 q869
lemma s871:SF 57797726261 4094 9:=tZ (Y 0x8c02c25c474500608810a14880c20e51069131239041644a79818a49c61689629c) s234
set_option maxHeartbeats 0 in
lemma s872:SF 57811619893 4094 9:=pS 18887098416 38924521477 u_1 0x20 0x1f [(57797726261,10)] (I s871 a3)
set_option maxHeartbeats 0 in
lemma q873:RF 57811619893 4095 9 [63]:=pR 18887098416 38924521477 u_1 0x20 0x20 [(u_102,9)] (I s864 a3)
lemma s874:SF 57811619893 4095 9:=sSp 63 4094 s872 q873
lemma s875:SF u_70 4091 7:=tZ (Y 0x30640a44b2862c67127566178978d2796) s399
set_option maxHeartbeats 0 in
lemma s876:SF 200753 4090 8:=pS 131120 69633 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s877:SF u_29 4090 8:=pS 18253742128 34359808001 u_26 0x20 0x1f [(200753,9)] (I s876 a3)
set_option maxHeartbeats 0 in
lemma s878:SF u_118 4090 8:=pS 18807390256 34628243457 u_17 0x20 0x1f [(u_29,9)] (I s877 a3)
set_option maxHeartbeats 0 in
lemma s879:SF 53448478769 4090 8:=pS 18819973168 34628505601 u_89 0x20 0x1f [(u_118,9)] (I s878 a3)
set_option maxHeartbeats 0 in
lemma q880:RF 53448478769 4091 8 [63]:=pR 18819973168 34628505601 u_89 0x20 0x20 [(u_70,8)] (I s875 a3)
lemma s881:SF 53448478769 4091 8:=sSp 63 4090 s879 q880
lemma s882:SF u_73 3967 7:=tZ (Y 0x48018160478500104a10b14a6567d758b28b89d5cb) s399
lemma s883:SF 50331651 3967 3:=tZ (Y 0x4004418988d9) s182
lemma s884:SF 54539059200 3967 4:=tZ (Y 0x58764870b74d7ce8913538d44473971c82134d7) s718
set_option maxHeartbeats 0 in
lemma s885:SF u_44 3967 9:=pS 18819842098 36809998337 u_9 u_47 0x248e5961 [(u_73,8),(50331651,4),(3221225475,4),(u_58,6),(54539059200,5)] (I s882 (I s883 (I s688 (I s689 (I s884 a3)))))
set_option maxHeartbeats 0 in
lemma s886:SF u_123 3963 9:=pS 18819973170 36810076161 u_6 0x20 0x1f [(u_44,10)] (I (sM 3963 s885) a3)
set_option maxHeartbeats 0 in
lemma q887:RF u_123 4091 9 [u_3]:=pR 18819973170 36810076161 u_6 0x20 0x20 [(53448478769,9)] (I s881 a3)
lemma s888:SF u_123 4091 9:=sSp u_3 3963 s886 q887
set_option maxHeartbeats 0 in
lemma q889:RF u_123 4095 9 [u_12]:=pR 18819973170 36810076161 u_6 0x20 0x20 [(u_44,9)] (I s811 a3)
lemma s890:SF u_123 4095 9:=sSp u_12 4091 s888 q889
lemma s891:SF u_101 4095 5:=tZ (Y 0x5814825c404608a10b34c28c18e2d03917cc81189040c311) s715
set_option maxHeartbeats 0 in
lemma s892:SF u_28 4095 9:=pS u_72 u_90 u_1 0x820820 0x8e3861 [(56908533813,8),(u_97,8),(u_101,6),(u_58,6)] (I s793 (I s860 (I s891 (I s810 a3))))
lemma s893:SF 56720621568 4095 5:=tZ (Y 0x5025845c568e710751) s791
lemma s894:SF 55848419328 4095 5:=tZ (Y 0x5025845c5) s791
lemma s895:SF 357912576 4095 5:=tZ (Y 0x38650a60b40c4466862922d21967175925d2) s715
lemma s896:SF 374865942 4095 5:=tZ (Y 0x5814825c404608a10b4cc51065168a40c44670b286) s715
lemma s897:SF 22548664341 4095 5:=tZ (Y 0x40030244400608a10b18e2ce792816897592) s715
lemma s898:SF 352407573 4095 5:=tZ (Y 0x2802c218400408440c44e6126967175925d2) s715
lemma s899:SF 5857302 4095 5:=tZ (Y 0x5814825c404608a10b34c28c18e2d03914cc40c314) s715
abbrev L900:List (ℕ×ℕ):=[(u_97,8),(22906490880,8),(u_102,9),(57797726261,9),(25082032151,9),(25087967255,9),(u_44,9),(57811619893,10),(u_123,10),(u_28,10),(56720621568,6),(55848419328,6),(u_62,6),(39728599077,6),(7633633287,6),(u_74,6),(357912576,6),(374865942,6),(u_101,6),(117469191,6),(323747859,6),(22548664341,6),(53448278016,6),(352407573,6),(u_56,6),(5857302,6)]
abbrev I900:List J:=j4 u_4 u_25 L900 (B 4095)
lemma hI900:I900=j4 u_4 u_25 L900 (B 4095):=rfl
abbrev f900 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_4 u_25 u_35 u_7 u_136 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r900:List h7:=r5 u_7 u_136 0x9659659659659659659659658618628a28a28e3 11 [] u_4 I900
lemma c900:d0 u_4 u_25 u_35 u_7 u_136 0x9659659659659659659659658618628a28a28e3 11 L900=true:=by decide +kernel
abbrev o900k:List (Bool×h7):=(r900).flatMap (fun s=>p0 u_4 u_7 u_136 10 (true,s))
set_option maxHeartbeats 0 in
lemma o900s_0:((o900k).take 158).all (f900 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o900s_1:(((o900k).drop 158).take 114).all (f900 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o900s_2:(((o900k).drop 272).take 99).all (f900 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o900s_3:(((o900k).drop 371).take 198).all (f900 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o900s_d4:((o900k).drop 569).all (f900 10)=true:=by decide +kernel
lemma o900s:(o900k).all (f900 10)=true:=I9 o900s_0 (n7 o900s_1 (n7 o900s_2 (n7 o900s_3 o900s_d4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o900:(r900).all (fun s=>!j8 u_4 u_25 u_35 u_7 u_136 11 true s.ls s.pz s.ws)=true:=P9 u_4 u_25 u_35 u_7 u_136 8 r900 (by decide +kernel) o900s
lemma s900:SF u_4 4095 11:=pSL hI900 c900 (I s860 (I s861 (I s864 (I s865 (I s866 (I s870 (I s811 (I s874 (I s890 (I s892 (I s893 (I s894 (I s843 (I s844 (I s846 (I s847 (I s895 (I s896 (I s891 (I s848 (I s807 (I s897 (I s809 (I s898 (I s791 (I s899 a3)))))))))))))))))))))))))) o900
lemma s901:SF 14114112 4095 7:=tZ (Y 0x1802022842c53804423044050841408128d4796897496516597) s793
lemma s902:SF 10385895 4095 8:=tZ (Y 0x8014468664760870b80c7cd78e8915121965971c82d731734e457) s870
lemma s903:SF 14380470 4095 8:=tZ (Y 0x8020664d60e710751352494414454) s808
lemma s904:SF 889412981 4095 8:=tZ (Y 0x10128740d719) s836
lemma s905:SF u_88 4095 8:=tZ (Y 0x80206512698) s808
lemma s906:SF u_99 4031 9:=tZ (Y 0x7811021826050427c72881c864b0928132166978cb4972dc4d7) (sW 4094 s352)
set_option maxHeartbeats 0 in
lemma s907:SF 937168375 4031 9:=pS 633340274 303828101 u_6 0x20 0x1f [(u_99,10)] (I s906 a3)
set_option maxHeartbeats 0 in
lemma q908:RF 937168375 4095 9 [u_10]:=pR 633340274 303828101 u_6 0x20 0x20 [(u_88,9)] (I s905 a3)
lemma s909:SF 937168375 4095 9:=sSp u_10 4031 s907 q908
lemma s910:SF u_64 4095 8:=tZ (Y 0x2804014825055871c05cd341002085045719) s836
lemma s911:SF 889412981 4094 9:=tZ (Y u_79) s507
set_option maxHeartbeats 0 in
lemma s912:SF 903306613 4094 9:=pS 633487728 269818885 u_1 0x20 0x1f [(889412981,10)] (I s911 a3)
set_option maxHeartbeats 0 in
lemma q913:RF 903306613 4095 9 [63]:=pR 633487728 269818885 u_1 0x20 0x20 [(u_64,9)] (I s910 a3)
lemma s914:SF 903306613 4095 9:=sSp 63 4094 s912 q913
lemma s915:SF 587348160 3967 4:=tZ (Y 0x20650c4cd30e5d160d64e75138d) s718
set_option maxHeartbeats 0 in
lemma s916:SF 937393600 3967 9:=pS 633487680 303905920 u_1 u_47 0x248e28a2 [(14380416,7),(u_98,7),(10385856,7),(357912576,6),(587348160,5)] (I s710 (I s818 (I s707 (I (sM 3967 s895) (I s915 a3)))))
set_option maxHeartbeats 0 in
lemma q917:RF 937393600 4095 9 [u_3]:=pR 633487680 303905920 u_1 0x20 0x20 [(u_64,9)] (I s910 a3)
lemma s918:SF 937393600 4095 9:=sSp u_3 3967 s916 q917
lemma s919:SF 5768598 4095 5:=tZ (Y 0x5814825c40462871882c708710c1d02114d0314) s715
lemma s920:SF u_51 4095 5:=tZ (Y 0x1822042c538244440508c14c8128d4897517) s791
lemma s921:SF 13847808 4095 5:=tZ (Y 0x2022842c58828048c510e090151414396457516) s791
lemma s922:SF 872418612 4095 5:=tZ (Y 0x40238444588880a8cb2042822c511a09c15d69c) s791
lemma s923:SF 145635 4095 5:=tZ (Y 0x4805815c528700740d04d1471cd) s715
lemma s924:SF 87381 4095 5:=tZ (Y 0x2802c21845845c848000240c44e08e10e20e) s715
abbrev L925:List (ℕ×ℕ):=[(14114112,8),(10385895,9),(14380470,9),(654473703,9),(889412981,9),(u_99,9),(u_88,9),(937168375,10),(903306613,10),(937393600,10),(5768598,6),(323747859,6),(9177315,6),(357912576,6),(5857302,6),(5592384,6),(u_51,6),(13048896,6),(13847808,6),(872418612,6),(158118,6),(145635,6),(87381,6),(117469191,6),(352407573,6)]
abbrev I925:List J:=j4 u_52 633487730 L925 (B 4095)
lemma hI925:I925=j4 u_52 633487730 L925 (B 4095):=rfl
abbrev f925 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_52 633487730 303905925 u_7 u_137 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r925:List h7:=r5 u_7 u_137 0x259659659659659659659658618628a28a28a3 11 [] u_52 I925
lemma c925:d0 u_52 633487730 303905925 u_7 u_137 0x259659659659659659659658618628a28a28a3 11 L925=true:=by decide +kernel
abbrev o925k:List (Bool×h7):=(r925).flatMap (fun s=>p0 u_52 u_7 u_137 10 (true,s))
set_option maxHeartbeats 0 in
lemma o925s_0:((o925k).take 182).all (f925 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o925s_1:(((o925k).drop 182).take 162).all (f925 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o925s_2:(((o925k).drop 344).take 190).all (f925 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o925s_d3:((o925k).drop 534).all (f925 10)=true:=by decide +kernel
lemma o925s:(o925k).all (f925 10)=true:=I9 o925s_0 (n7 o925s_1 (n7 o925s_2 o925s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o925:(r925).all (fun s=>!j8 u_52 633487730 303905925 u_7 u_137 11 true s.ls s.pz s.ws)=true:=P9 u_52 633487730 303905925 u_7 u_137 8 r925 (by decide +kernel) o925s
lemma s925:SF u_52 4095 11:=pSL hI925 c925 (I s901 (I s902 (I s903 (I s836 (I s904 (I s808 (I s905 (I s909 (I s914 (I s918 (I s919 (I s807 (I s817 (I s895 (I s899 (I s722 (I s920 (I s715 (I s921 (I s922 (I s850 (I s923 (I s924 (I s848 (I s898 a3))))))))))))))))))))))))) o925
set_option maxHeartbeats 0 in
lemma q926:RF u_40 4095 11 [u_18]:=pR u_104 u_105 u_7 0x20 0x20 [(u_45,11)] (I s821 a3)
lemma s927:SF u_40 4095 11:=sSp u_18 3839 (sW 3839 s752) q926
lemma s928:SF 22554170688 4095 7:=tZ (Y 0x18020228448510088240000c78e5110858113961568d1456) s793
lemma s929:SF u_69 4095 7:=tZ (Y 0x2002822c450578030200458288e1118c54421575c2) s793
lemma s930:SF 39738300736 4095 7:=tZ (Y 0x1802022c44858801024028cc14e50280e397017) s793
lemma s931:SF 56706993460 4095 7:=tZ (Y 0x20040288410538080a08b28c2c06807114408c015d75e) s793
lemma s932:SF 52626398272 4095 7:=tZ (Y 0x1802822c448578000230480458e0903918c51514578905c4110) s793
abbrev L933:List (ℕ×ℕ):=[(56908537205,10),(u_36,10),(u_45,11),(u_38,11),(u_92,11),(u_4,12),(u_52,12),(u_40,12),(162279,8),(56908533813,8),(220533,8),(22554170688,8),(25081937943,8),(u_69,8),(22906490880,8),(39738300736,8),(u_43,8),(22548665685,8),(56706993460,8),(52613553265,8),(52626398272,8),(u_44,9),(u_129,9)]
def I933:List J:=[⟨55,0xffffffff000000000000000ffff,0xc010030020040180600c0100401000000000010084000010413183,0xffffffff000000000000000ce7c,0xc010030020040180600c0100401ffffffff001008400001041ce7c,0xc010030020040180600c0100401000000000010084000010410000,0x1000000041040040000000000040040,0,0x1000000041040040000000000040040,0x1040041041000001001041041041001001⟩,⟨3520,0xfffff00000000000000000000fff0000,0x300e00c01c038060180300e000000030060304010002084038e4204,0xfffff00000000000000000000c710000,0x300e00c01c038060180300efffff00300603040100020840c714204,0x300e00c01c038060180300e00000003006030401000208400004204,0x40000000001001000040000040000000,0,0x40000000001001000040000040000000,0x1001041041040040041001041001041041⟩,⟨225280,0x1fffff00000000000000000000007ff0000000,0xc0300700e00c038060000000380601c0180c08200080138e0100408,0x1fffff00000000000000000000004710000000,0xc0300700e00c038061fffff0380601c0180c0820008014710100408,0xc0300700e00c038060000000380601c0180c0820008010000100408,0x1040001001000001000000040000001000,0,0x1040001001000001000000040000001000,0x1040040041040041041001041040041⟩,⟨u_65,0x3ffffe0000000000000000000000003ff8000000000,0x700c0380300300000001c0300c0180e00e0300040111ce0104200010,0x3ffffe0000000000000000000000002318000000000,0x700c0380300303ffffe1c0300c0180e00e0300040112318104200010,0x700c0380300300000001c0300c0180e00e0300040110000104200010,0x1000041041000001001041000001000001,0,0x1000041041000001001041000001000001,0x41000000041040040000041040041040⟩,⟨u_66,0xffffffffc00000000000000000000000000fffc000000000000,0x80300000000000c0080600c030060300100401006660100000000820,0xffffffffc00000000000000000000000000999c000000000000,0x80300ffffffffcc0080600c03006030010040100999c100000000820,0x80300000000000c0080600c030060300100401000000100000000820,0x1040041040040041041000000040041,0,0x1040041040040041041000000040041,0x1040001000001001000000041041001000⟩,⟨u_91,0xfffff00000000000000000000000000000000fff0000000000000000,0xc00c01c030070180300c0380c00e0180e388802004208008040,0xfffff000000000000000000000000000000001c70000000000000000,0xfffffc00c01c030070180300c0380c00e01801c78802004208008040,0xc00c01c030070180300c0380c00e01800008802004208008040,0x1001001000000000,0,0x1001001000000000,0x1041041041041041040040040041041041⟩,⟨u_10,0x3ff000001ffc0000000000003ff0000000003f007c0000003f0000,0x14400091122000088220441104c0002402814007001c420820311081,0x3ff000001ffc0000000000003ff0000000003800600000000e0000,0x147ff091123ffc088220441104fff0240281403800604208200e1081,0x14400091122000088220441104c00024028140000000420820001081,0x1000000040000000000000000000,0,0x1000000040000000000000000000,0x1041040041041001041041041041041041⟩,⟨u_3,0x1ff000000000000000007f,0xa9152524644549521c8a9162590aa54935200208222084104082007c,0x1ff0000000000000000003,0xa9152524644549521c8a9162590aa549353ff2082220841040820003,0xa9152524644549521c8a9162590aa549352002082220841040820000,0x1041041041040041040000000000041,0,0x1041041041040041040000000000041,0x1040000000000001000001041041041000⟩,⟨u_18,0xffe00000000003ffffc00000000000000f800003ffc00000,0x40881a02000a06012051080000111880480a0410098108031c402102,0xffe00000000003ffffc000000000000006000000e3800000,0x40881a02ffea060120510bffffd11880480a041006010800e3802102,0x40881a02000a06012051080000111880480a04100001080000002102,0x41040000000000000000000000001000,0,0x41040000000000000000000000001000,0x1000001041041041041041041041040041⟩,⟨u_19,0xffc00000000000007fe0000000000000ffe00fc000001f8000000f80,0x224048088090a40004208422044212000491c0444011a081040e00,0xffc00000000000007fe0000000000000ffe00e0000000e0000000180,0xffe24048088090a47fe4208422044212ffe49e0044400e2081040180,0x224048088090a40004208422044212000490004440002081040000,0x1000000000040000000001000001000000,0,0x1000000000040000000001000001000000,0x41041041001041041040041040041041⟩,⟨u_32,0xfff000003ff801ffc0000000fff00000000f003e07c0000f000,0x200800081102000410002088020000080502820900220440208c000,0xfff000003ff801ffc0000000fff000000006001c03800003000,0x2008fff811023ffc11ffe0880200fff805028206001c03802083000,0x2008000811020004100020880200000805028200000000002080000,0x40001001040000000000000000,0,0x40001001040000000000000000,0x1041041001040040001041041041041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI933:I933=j4 u_0 u_13 L933 (B 4095):=by rfl
abbrev f933 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_13 u_14 u_8 u_138 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r933:List h7:=r5 u_8 u_138 0x249259659659659659659658618628a28e3 13 [u_32,u_19,u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63] u_0 I933
lemma c933:d0 u_0 u_13 u_14 u_8 u_138 0x249259659659659659659658618628a28e3 13 L933=true:=by decide +kernel
abbrev o933k:List (Bool×h7):=(r933).flatMap (fun s=>p0 u_0 u_8 u_138 12 (true,s))
set_option maxHeartbeats 0 in
lemma o933s_0:((o933k).take 1).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_1:(((o933k).drop 1).take 2).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_2:(((o933k).drop 3).take 4).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_3:(((o933k).drop 7).take 3).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_4:(((o933k).drop 10).take 6).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_5:(((o933k).drop 16).take 5).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_6:(((o933k).drop 21).take 1).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_7:(((o933k).drop 22).take 2).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_8:(((o933k).drop 24).take 7).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_9:(((o933k).drop 31).take 11).all (f933 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o933s_d10:((o933k).drop 42).all (f933 12)=true:=by decide +kernel
lemma o933s:(o933k).all (f933 12)=true:=I9 o933s_0 (n7 o933s_1 (n7 o933s_2 (n7 o933s_3 (n7 o933s_4 (n7 o933s_5 (n7 o933s_6 (n7 o933s_7 (n7 o933s_8 (n7 o933s_9 o933s_d10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o933:(r933).all (fun s=>!j8 u_0 u_13 u_14 u_8 u_138 13 true s.ls s.pz s.ws)=true:=P9 u_0 u_13 u_14 u_8 u_138 10 r933 (by decide +kernel) o933s
lemma q933:RF u_0 4095 13 [u_32,u_19,u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=pRL hI933 c933 (I s801 (I s802 (I s821 (I s823 (I s859 (I s900 (I s925 (I s927 (I s833 (I s793 (I s798 (I s928 (I s867 (I s929 (I s861 (I s930 (I s800 (I s796 (I s931 (I s794 (I s932 (I s811 (I s840 a3))))))))))))))))))))))) o933
lemma q934:RF u_0 4095 13 [u_19,u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_32 2047 (sW 2047 s334) q933
lemma q935:RF u_0 4095 13 [u_18,u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_19 3071 s790 q934
lemma q936:RF u_0 4095 13 [u_3,u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_18 3839 s754 q935
lemma q937:RF u_0 4095 13 [u_10,u_11,u_2,u_5,u_12,4032,63]:=rSp u_3 3967 s735 q936
lemma q938:RF u_0 4095 13 [u_11,u_2,u_5,u_12,4032,63]:=rSp u_10 4031 s655 q937
lemma q939:RF u_0 4095 13 [u_2,u_5,u_12,4032,63]:=rSp u_11 4063 s625 q938
lemma q940:RF u_0 4095 13 [u_5,u_12,4032,63]:=rSp u_2 4079 s570 q939
lemma q941:RF u_0 4095 13 [u_12,4032,63]:=rSp u_5 4087 s531 q940
lemma q942:RF u_0 4095 13 [4032,63]:=rSp u_12 4091 s487 q941
lemma q943:RF u_0 4095 13 [63]:=rSp 4032 4093 s454 q942
lemma q944:RF u_0 4095 13 []:=rSp 63 4094 s395 q943
lemma s945:SF u_0 4095 13:=g6 q944
lemma s_dup2_13:V 33814345695 (B 4095) 13:=Z (M':=u_0) (A':=B 4095) (xs:=[(3,5),(9,11),(15,17),(21,23),(27,29),(33,35)]) (by decide +kernel) s945
set_option maxHeartbeats 0 in
lemma s946:SF u_22 1535 14:=pS 19023446394 49696030341 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x1f [(u_0,15)] (I (sM 1535 s334) a3)
set_option maxHeartbeats 0 in
lemma q947:RF u_22 2047 14 [8726282760]:=pR 19023446394 49696030341 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(u_0,14)] (I (a8 (A':=B 4095) (by decide +kernel) s945) a3)
lemma s_full_aone:V u_22 (B 2047) 14:=g6 (c5 8726282760 (A':=B 1535) (by decide +kernel) (k9 [] s946) q947)
set_option maxHeartbeats 0 in
lemma q948:RF u_22 4095 14 [u_32]:=pR 19023446394 49696030341 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(33814345695,14)] (I s_dup2_13 a3)
lemma s_full_all:V u_22 (B 4095) 14:=g6 (c5 u_32 (A':=B 2047) (by decide +kernel) (k9 [] s_full_aone) q948)
lemma Zo:d5 c6 14:=e0 (a8 (A':=B 4095) (by decide +kernel) s_full_all)
end Cert
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Aq g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19023446394:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c6 (Df c6) (g5 x9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aX i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 x9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 x9 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zs Fw (Nat.le_of_not_lt h))
 have hfin:g5 (L2 C.gates x9) C.output=g4:=by
  rw [← aW,g5,aB,List.map_map]
  congr 1;unfold x9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K1 (nu2:=1) (aC C.gates hF J4.1 J4.2.1 12 x9 (Df c6) Fw bO hinv C.output hfin) hs (by rw [Wu];exact hN)
 rw [← J4.2.2] at hb
 exact Zo hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cU (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19023446394:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124963__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def As:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[1,7]⟩,⟨.or,[4,10]⟩,⟨.or,[9,11]⟩,⟨.or,[12,3]⟩,⟨.or,[12,8]⟩,⟨.and,[13,17]⟩,⟨.or,[18,14]⟩,⟨.or,[19,2]⟩,⟨.or,[15,5]⟩,⟨.or,[19,21]⟩,⟨.and,[16,22]⟩,⟨.or,[21,8]⟩,⟨.and,[20,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem cQ:PEqualNP.MetaComplexity.FanInTwo As:=by
 intro g hg
 simp only [As,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124963__k15_aux
open PEqualNP.Outside.V_meta_124963__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124963__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19023446394 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19023446394 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨As, cQ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cU C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
