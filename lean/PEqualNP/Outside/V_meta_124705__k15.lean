import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0, and PEqualNP/Outside/V_meta_124718__k15.lean (PR #167575,Odinfree),Apache-2.0, extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
namespace PEqualNP.Outside.V_meta_124705__k15_aux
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
def m9:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m9 u (un - 1) (insert z d) av)
def Fv (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q4 bop uop false s z s'/\i8 nu zs s') \/
   (0 < nu/\q4 bop uop true s z s'/\i8 (nu - 1) zs s')
variable {bop uop goal}
lemma B1 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma O9 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B1 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D5 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma W3 {u un:ℕ} {d av1 av2:ad α}
  (h:m9 bop uop u un d av1) (f:av2 ⊆ av1):m9 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ev {u un m mn:ℕ} {d av:ad α}
  (hr:m9 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B1 (D5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Eh {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av) :
 m9 bop uop (u+1) un d av:=inl h
lemma Ej {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m9 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m9 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ee {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m9 bop uop u un h s) (hs:q4 bop uop isU s z s') :
  m9 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using W3 (Ej hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using W3 (Ek hr ha hz) (ce z e)
lemma Ef {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i8 bop uop goal d zs s) (g:d<=nu2) :
  i8 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Et {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i8 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ef i (by omega)⟩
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
lemma Ea {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D5 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D5 hb f⟩)
lemma o4 {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yj (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Yk (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma W9 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def H0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H0 bop uop false ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\H0 bop uop true ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop goal}
lemma n9 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n4 bop uop goal nu ls zs s) :
  i8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yp {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Zr {k j:ac} {s0 s1 h8:ad ℕ} {z1 z2:ℕ}
  (h1:q4 bop uop k s0 z1 s1) (h2:q4 bop uop j s1 z2 h8)
  (v:¬ H0 bop uop j z1 s1 z2 h8) :
  (∃ s' ⊆ s0,q4 bop uop k s' z1 h8) \/
  (z2 < z1/\∃ sm,q4 bop uop j s0 z2 sm/\q4 bop uop k sm z1 h8):=by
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
def E3:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E3 xs ys)
 | _,_=>False
lemma Yo (d:W ℕ) {xs ys:W ℕ} (h:E3 xs ys) :
  E3 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aD:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E3 ys xs:=by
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
def r0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q4 bop uop false s0 z sm/\r0 bop uop un zs sm s) \/
   (0 < un/\q4 bop uop true s0 z sm/\r0 bop uop (un - 1) zs sm s)
lemma Zb {u1 u2:ℕ} {p q:W ℕ} {s0 s1 h8:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:r0 bop uop u2 q s1 h8) :
  r0 bop uop (u1+u2) (p++q) s0 h8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zs {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 h8:ad ℕ} {z:ℕ}
  (h1:r0 bop uop un p s0 s1) (h2:q4 bop uop isU s1 z h8) :
  r0 bop uop (un+isU.toNat) (p++[z]) s0 h8:=by
 apply Zb h1
 cases isU with
 | false=>exact ⟨h8,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h8,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Yc {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:i8 bop uop goal u2 q s1) :
  i8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yl {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r0 bop uop un p s0 s) :
  m9 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 h8:ad ℕ),
   m9 bop uop u un0 e s1->r0 bop uop un1 p s1 h8 ->
   m9 bop uop (u+p.length) (un0+un1) e h8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ee hr i;have d:=ih (u+1) un0 un1 sm h8 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ee hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm h8 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yf:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r0 bop uop d L f e/\q4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Yz {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i8 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i8 bop uop goal m ys s')->¬ E3 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r0 bop uop h l s0 s ->
   i8 bop uop goal f k s ->
   n4 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q4 bop uop n s z2 d ->
    i8 bop uop goal i k d ->
    H0 bop uop n (l.getLastD 0) s z2 d /\
    n4 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:H0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Yf prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zr zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m9 bop uop prev_rev.reverse.length zf ze s' :=
        W3 (Yl hs0 u) hs'sub
       have w:i8 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ea w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B1 (Ev zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Et zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i8 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i8 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i8 bop uop goal m ys s0 :=
        Ef (Yc u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E3 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Yo prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r0 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zs x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Zv {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Et h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i8 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  aD t (fun xs=>∃ s ⊆ g,i8 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Yz hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma bP {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma cA {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Xz {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 bP L f c h1 h2
lemma y6 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 cA L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma bS {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma N4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Fp {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i0 (a b:ℕ):land a b=a&&&b:=rfl
lemma i6 (a b:ℕ):lor a b=a|||b:=rfl
lemma r3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c8 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma P4 (x l:ℕ):c8 x l=(x/32^l) % 32:=by
 unfold c8;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o9 (x:ℕ):c8 x 0=x % 32:=by rw[P4];simp
lemma o8 (x l:ℕ):c8 x (l+1)=c8 (x/32) l:=by
 rw[P4,P4,Nat.div_div_eq_div_mul,cn,co]
lemma u4 (x y l:ℕ):c8 (x&&&y) l=c8 x l&&&c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p0 (x y l:ℕ):c8 (x|||y) l=c8 x l|||c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma W6:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 x l+c8 y l < 32) ->
  x+y < 32^L/\∀ l < L,c8 (x+y) l=c8 x l+c8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c8 (x/32) l+c8 (y/32) l < 32:=fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o9,o9,o9,g]
    | succ l=>rw[o8,o8,o8,h];exact f l (dc hl)
lemma l9:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 y l<=c8 x l) ->
  x - y < 32^L/\∀ l < L,c8 (x - y) l=c8 x l - c8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[o9] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c8 (y/32) l<=c8 (x/32) l:=fun l hl=>by
   simpa[o8] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,c8 b l<=c8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[o9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o9,o9,o9,f]
  | succ l=>rw[o8,o8,o8,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*l4 K rest
lemma t9:∀ (L x:ℕ),x < 32^L ->
  (x&&&f8 L=f8 L<->∀ l < L,16<=c8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 32&&&b % 32=b % 32/\(a/32)&&&(b/32)=b/32):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 5
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 5
     . have d:(32:ℕ)=2^5:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(32:ℕ)=2^5:=by decide
       have hr':r=(r - 5)+5:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 5)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(16+32*f8 L) % 32=16:=by omega
  have hd:(16+32*f8 L)/32=f8 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o9];exact h0
    | succ l=>rw[o8];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma N6 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  l4 K d < 32^d.length /\
  ∀ l < d.length,c8 (l4 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o9];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o8];have g:((16+K - p.2)+32*l4 K e)/32=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t8 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Z7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma P8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aK {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n6:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n6 n
lemma X6 (L:ℕ):n6 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n6;rw[cn,co];omega
lemma G3 (L l:ℕ) (hl:l < L):c8 (n6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n6
  cases l with
  | zero=>rw[o9];omega
  | succ l =>
   rw[o8];have d:(1+32*n6 L)/32=n6 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ye (L:ℕ):f8 L=16*n6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n6;rw[ih];omega
lemma Zm (L:ℕ):shiftRight (f8 L) 4=n6 L:=by
 change (f8 L)>>>4=n6 L;rw[Nat.shiftRight_eq_div_pow,Ye];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H6 (x y l:ℕ):c8 (x^^^y) l=c8 x l^^^c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Fc {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ep:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 x l=c8 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma aS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma aZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma X9 (a b:ℕ):a<=a|||b:=by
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
lemma X5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact X9 (a&&&b) a
lemma Eq (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact X5 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fm (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma El {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Em {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[H1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u0 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dy {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (e8 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e8 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u0 M' f).mp h with h0 | h1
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
     intro j l;rw[u0] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u0 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,Nat.zero_or];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bn,cm];exact k
           . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' z).mp y with h0 | h1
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
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases El av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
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
     rw[zb,Bool.eq_iff_iff,u0,u0,H1 z2];constructor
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
       rcases (u0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
    . rcases Em z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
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
def w8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w8 l
lemma Z0 (l:W ac) (i:ℕ):(w8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w8]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w8,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w8];cases b
   . simp
   . simp;omega
lemma Q4 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma eA (d:W (ℕ×ℕ)) (w:ℕ):q8 d w=w8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q8 tl w))) (Nat.mul 2 (q8 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.1<;>simp
lemma dZ (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.2<;>simp
lemma Fa {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q8 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[eA,Z0,Fa]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dZ,Z0,Fa]
lemma cI (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a&&&b)=q8 d a&&&q8 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma cQ (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a|||b)=q8 d a|||q8 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma cG (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma cO (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma cJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q8 d (M^^^a)=(2^d.length - 1)^^^q8 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma cH {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Z3 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t1 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Z3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Z3 (p,q)).map fun q=>(p,q))
lemma X4 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t1 M d cells<->pq ∈ H8 M d cells:=by
 simp only[t1,H8,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Z3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Y5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t1 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[X4] at e;simp only[H8,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n8 where
 | nil:n8
 | cons:J->ℕ->n8->n8
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d8 where
 | nil:d8
 | cons:J->ac->ℕ->d8->d8
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def M7 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Ah {α:Type} (n:ℕ) (f:ℕ->α):M7 n f=f n:=rfl
lemma e9 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A0 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A4 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma cK (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=true:=by
 unfold i3;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma bV (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A4 ls a s=true:=by
 unfold A4;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o5 (ls a b s:ℕ):i3 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[g3]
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
def e7 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma z7 (d:ac):d4 d []=0:=rfl
lemma o2 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e7 d w)|||d4 d ws:=rfl
lemma z3 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[z7]
 | cons x xs ih=>simp[o2,ih,bk]
lemma Y2 (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z3,ih,o2,o2,z7,cs,bl]
lemma m0 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[z7]
 | cons w ws ih=>simp[o2,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E5 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E5 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,h8::_=>lor (e7 d w2) h8::e
  | _,[]=>[0]
lemma bD (d:ac):∀ ws:W J,
  E5 d ws=match ws with | []=>[] | _::tl=>d4 d tl::E5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E5
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (d4 false ws);rw[ih]
lemma j6 (ws:W J):c4 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c4 ws)=lor w.s1 (d4 true ws);rw[ih]
def q6:W J->n8
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q6 tl)
def f4:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (b4 tl) (f4 tl)
def E2 (l:n8):W J:=n8.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l8 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma X3 (ws:W J):E2 (q6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E2 (q6 tl)=w::tl;rw[ih]
lemma j1 (ws:W J):l8 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l8 (f4 tl)=w::tl;rw[ih]
def Ag (ws:W J) (k:ℕ->e6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma Q0 (ws:W J) (k:ℕ->e6->ac) :
  Ag ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c4 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d8
 | []=>.nil
 | w::tl=>.cons w (ck w) (c4 tl) (f5 ck tl)
def k9 (l:d8):W J:=d8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k9 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f5 ck tl)=w::tl;rw[ih]
def Ad (pz h:ℕ) (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma P5 (pz d:ℕ) (ws:W J) (k:ℕ->d8->ac) :
  Ad pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c4 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Z2 (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fd (ws:W J) (k:ℕ->d8->ac) :
  Z2 ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c4 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Q3 (ws:W J) (k:ℕ->n8->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n8->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P9 (ws:W J):∀ k,Q3 ws k=k (b4 ws) (q6 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Q3 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e4 tl
lemma H5 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma P1 (l1 l2:W J):e4 (l1++l2)=(f6 l1&&&f6 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f6,e4]
 | cons w tl ih =>
  simp only[ci,e4,f6,H5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma O6 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H5,ih];simp[f6,bl]
lemma Y7 (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,P1,O6,ih];simp only[f6,e4,cs,Nat.and_zero];rw[bo,bl]
lemma Y8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma G4 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u5 (ws:W J):∀ s d k,
  r9 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f6,e4]
 | cons w tl ih =>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i6,bk]
  . simp only[f6,e4,i6,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Fn (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma aU (ws:e6):∀ s d k,Fn ws s d k=r9 (l8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m6 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n7 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w9 d w|||n7 d tl
lemma O3 (d:ℕ) (l1 l2:W J) :
  n7 d (l1++l2)=n7 d l1|||n7 d l2:=by
 induction l1 with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih,bk]
lemma X2 (d:ℕ) (l:W J):n7 d l.reverse=n7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O3,ih];simp[n7,bl]
lemma Zy (d:ℕ) (ws:W J) (r:ℕ) :
  (n7 d ws).testBit r=ws.any (fun w=>(w9 d w).testBit r):=by
 induction ws with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih]
def o3 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma P0 (d:ℕ) (ws:W J):∀ e k,
  o3 d ws e k=(ws.all (m6 d)&&k (e|||n7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o3,n7]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o3 d tl (lor e w.a0) k) (o3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m6,w9,n7,i6,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def I1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma aT (d:ℕ) (ws:e6):∀ e k,I1 d ws e k=o3 d (l8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (I1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (I1 d tl (lor e w.a0) k) (I1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;o3 e ws 0 fun g=>beq g f
lemma H4 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m6 (d^^^e4 ws))&&beq (n7 (d^^^e4 ws) ws) d):=by
 unfold l5;rw[u5,P0];simp
def X7 (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun h8 d2 =>
 Fn e h8 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o3 d i l fun c1 =>
    o3 d j c1 fun c2 =>
    I1 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma N5 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  X7 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (l8 d)):=by
 unfold X7;rw[u5,u5,aU,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l8 d))|||e4 (l8 d))) =
   e4 (nw::e5 e f (l8 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (l8 d)).testBit r<;>cases (e4 (l8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l8 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l8 d))
 simp only[g3,aT,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Z1 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ez (ws:d8):∀ s d k,Z1 ws s d k=r9 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z6 (d:ℕ) (ws:d8) (e:ℕ) (k:ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ey (d:ℕ) (ws:d8):∀ e k,z6 d ws e k=o3 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z6 d tl (lor e w.a0) k) (z6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def N1 (j m k l:ℕ) (e:J) (h i:W J) (f:d8):ac :=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r9 i s1 d1 fun h8 d2 =>
 Z1 f h8 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o3 d h (lor g e.s0) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o3 d h (lor g e.a0) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (o3 d h (lor g e.s1) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y7 (i:ℕ) (nw d:J) (f g:W J) (e:d8) :
  N1 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e5 f g (k9 e)):=by
 unfold N1;rw[u5,u5,Ez,u5,H4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k9 e))|||e4 (k9 e))) =
   e4 (nw::d::e5 f g (k9 e)):=by
  simp only[e5,e4,f6,P1,H5,Y7,O6,i0,i6];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f6 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f6 (k9 e)).testBit r<;>cases (e4 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k9 e))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,i6,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def N0 (k h g f:ℕ) (i j:W J) (e:d8):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun h8 d2 =>
 Z1 e h8 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o3 d i l fun c1 =>
   o3 d j c1 fun c2 =>
   z6 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma M8 (g:ℕ) (nw:J) (e f:W J) (d:d8) :
  N0 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (k9 d)):=by
 unfold N0;rw[u5,u5,Ez,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k9 d))|||e4 (k9 d))) =
   e4 (nw::e5 e f (k9 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (k9 d)).testBit r<;>cases (e4 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k9 d))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Z8 (d:ℕ) (ws:W J)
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
lemma Fe (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Z8 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m6 d w) with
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
   match f++l.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m6 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Z8;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma cR (z:ℕ) (ws:W J):B5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (B5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t0 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)) false (beq z 0)
def n2 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z 0)
def n3 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)
lemma Fb {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t0 d z ws=true:=by
 unfold t0;simp only[g3,cR]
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
lemma Ym {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n2 z ws=true:=by
 unfold t0 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
lemma Yv {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n3 d z ws=true:=by
 unfold t0 at h;unfold n3;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
def i5 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def u8 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fk (d:ℕ) (ws:W J):u8 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u8];rfl
  | cons _ _=>simp[u8]
def v0 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x9 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w6 (ws:W J):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw[ih]
def i9 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Z9 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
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
       i5 l j fun r =>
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
     (t0 k tt ws))
    (beq (land f d) d))
  (A4 ls a.tt tt)
def B4 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Z9 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G9 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n8) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i9 d tt i j h g o a b fun nw=>i5 s (E2 l) fun m=>i5 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H2 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n8) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j0 d tt i j h g p a b fun nw=>i5 t (E2 l) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n3 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n8) (f:W J) (e:ℕ):ac :=
 n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H2 o n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G9 n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E0 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n8) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i9 e tt o v n l x a b fun nw =>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      (j0 e tt o v n l x a b fun nw =>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      u)
    (Bool.rec (n2 tt ws) (n3 z1 tt ws) u)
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
def P2 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n8) (i:W J) (g:ℕ):ac:=n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E0 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E0 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) r [] g)) t i g
def z8 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e6.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def w4 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (l1:d8):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i9 d tt f i h e l a b fun nw=>i5 o (k9 j) fun m=>i5 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 tt ws)
def I0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j0 d tt f i h e n a b fun nw=>i5 p (k9 j) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 l tt ws)
def B2 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n t h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def B3 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n u h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n3 t tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def Y6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d8) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i9 e tt i n h g o a b fun nw=>i5 s (k9 j) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Y9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d8) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j0 e tt i o h g p a b fun nw=>i5 t (k9 j) fun m=>i5 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n3 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D1 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D4 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (I0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def O0 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d8) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B2 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def O1 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (B3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (I0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o6 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o7 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d8) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (I0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Ab (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D1 l e d pz h ws a b j f i k g tt)
       (O0 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (O0 l e d pz h ws a b a j f i k g tt)
       (o6 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Af (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D4 i m e d pz h ws a b k f j l g tt)
       (O1 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (O1 i m e d pz h ws a b a k f j l g tt)
       (o7 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Y0 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8):ac :=
 let dA:=D1 s o k pz r ws
 let dO:=D4 v s o k pz r ws
 let m (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E6 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d8):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=D1 m h e pz l ws
   let drO:=D4 n m h e pz l ws
   let doA:=Ab m h e pz l ws
   let doO:=Af n m h e pz l ws
   r9 ws 0 0 fun _ d =>
   Z8 (xor m d) ws
    (Ad pz h ws fun _ p=>w4 ls doA doO p)
    (fun v1 =>
     w4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     w4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Y0 n m h e ls pz l ws l1d))
  (Ad pz h ws fun _ p =>
   w4 ls (o6 m h e pz true l ws) (o7 n m h e pz true l ws) p)
  (beq o m)
def G6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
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
       (i9 e tt l o h f n a b fun nw =>
        i5 t (k9 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G8 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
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
       (j0 e tt l o h f n a b fun nw =>
        i5 t (k9 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n3 u tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Z6 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i9 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     (j0 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     z0)
    (Bool.rec (n2 tt ws) (n3 zc tt ws) z0)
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
       (X7 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z8 ls za zb l2
def I5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d8):ac :=
 Bool.rec
  (w4 ls (fun a _ b _=>G6 h e d pz f ws a b)
          (fun a _ b _=>G8 i h e d pz f ws a b) j)
  (Ag ws fun _ l2=>Z6 i h e d ls pz f ws l2)
  (beq g h)
def I6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i9 g tt h l x q z0 a b fun nw =>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        (j0 g tt h l x q z0 a b fun nw =>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (Bool.rec (n2 tt ws) (n3 zb tt ws) w)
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
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z8 ls y za l2
def P6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let d:=succ nk;Bool.rec (Bool.rec false (Q3 ws fun h l0=>Bool.rec false (Bool.rec (P2 j k g e d sz ls pz f ws l0 [] 0) (H3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u8 i ws)
def Q1 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Ag ws fun d l2=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (I6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Z2 ws fun d l1d=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (E6 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Z2 ws fun d m=>Bool.rec (B4 h j g d ls pz false i ws ws []) true (I5 h j g f d ls pz k ws m)) (beq sz e)) (Q3 ws fun d l0=>Bool.rec false (H3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u8 l ws)
def w3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u8 d ws,fun _ _ ws=>u8 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v0 false d f ws,fun _ _ ws=>v0 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x9 false h d f ws,fun _ _ ws=>x9 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(P6 h d i g e (succ (succ k2)) ih0,Q1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w3 g d e h f k).2 ls pz ws else (w3 g d e h f k).1 ls pz ws
lemma N8 (f e g h d k:ℕ) :
  w3 f e g h d (k+3) =
   (P6 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1,
    Q1 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1
    (w3 f e g h d (k+2)).2):=by
 rfl
def A3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (d4 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 v tt ws else n2 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 4
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A3 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A3 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def D9 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7 :=
 let tt:=xor h a.tt
 if !A4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t0 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d4 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v3 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  D9 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v3 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u9 (f g e nk:ℕ) (p:ac×g7):W (ac×g7) :=
 let sz:=g6 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d4 false p.2.ws) g then
   (i4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v3 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m1 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m2 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g7->ac) :
  (A3 d chkT chkS ls pz c).any f =
   if chkT then (beq (d4 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A3;cases chkT<;>cases chkS<;>cases beq (d4 false c) d<;>cases l5 d c<;>simp
lemma N2 (nw a b:J) (e f d:W J) :
  d4 false (nw::a::b::e5 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma y8 (nw a:J) (e f d:W J) :
  d4 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma Zt (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (G9 l e (shiftRight e 4) pz j ws a b k (b4 f) m n (q6 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G9 i9 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d4 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n2 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws<;>simp[i,g,m2]
lemma aA (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (H2 g m e (shiftRight e 4) pz k ws a b l (b4 f) n o (q6 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H2 j0 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d4 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n3 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 g (lor a.tt b.tt) ws<;>simp[j,i,m2]
lemma O2 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   H3 i l d (shiftRight d 4) ls pz f ws (q6 m) g n =
    (i4 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt)))
    (q6 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k5,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Zt i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using aA i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold H3
  change Bool.rec (motive:=fun _=>ac) (H3 i l d (shiftRight d 4) ls pz f ws (q6 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Ex (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 r) i n =
    (i4 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E0 h o d (shiftRight d 4) e sz pz l ws g a b j (b4 f) i k (q6 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i3 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E0 i9 j0 k4 e5
  simp only[f3,g3,A0,k6,X3,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i3 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n3 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold P2
  change Bool.rec (motive:=fun _=>ac) (P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            E0 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            E0 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt)))
     (q6 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k5,e7,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Y4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   B4 i l e j ls pz d k ws o g=true ->
    (v3 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (B4 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[v3,aq,af];rcases h with h1 | h2
  . left;unfold D9;simp only[Z9,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A4 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t0 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A0,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m1,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d4 false g) (d4 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d4 false g) (d4 false m)) a.a0) a.s0) l=true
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
abbrev F9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev L8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev L7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev Q5 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev Q6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (L7 ls doAnd doOr a pre rest [] pre1 pre0) (L8 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev Q7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma O5 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  z8 ls p u (f4 ws)=true ->
   (i4 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z8;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   F9 p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e9,e9,f3,f3,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L8 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A0] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L7 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X9 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I8 ls u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I7 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X9 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   Q5 p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   Q6 ls p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
   Q7 ls p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma N7 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i4 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   z8 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z8;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   F9 q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L8 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I8 ls w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o5 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q5 q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q6 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q7 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i4,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma N9 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fAnd a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fOr a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  w4 ls n o (f5 ck ws)=z8 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=F9 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,F9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=L8 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,L8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=L7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,L7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=I8 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,I8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=I7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,I7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=Q5 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q5];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=Q6 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q6];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=Q7 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,Q7];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold w4 z8;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma A8 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d8) (tt:ℕ) :
  D1 j e d pz h ws a b i f k l g tt =
  o6 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma A9 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d8) (tt:ℕ) :
  D4 i k e d pz h ws a b j f l m g tt =
  o7 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D4 o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma D6 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ) :
  Ab l e d pz h ws a ka b kb j f i k g tt =
  o6 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Ab
 cases ka<;>cases kb
 . exact A8 ..
 . simp[O0,o6,g3]
 . simp[O0,o6,g3]
 . rfl
lemma D8 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ) :
  Af i m e d pz h ws a ka b kb k f j l g tt =
  o7 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Af
 cases ka<;>cases kb
 . exact A9 ..
 . simp[O1,o7,g3]
 . simp[O1,o7,g3]
 . rfl
lemma En (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8) :
  Y0 g h e d ls pz f ws l1 =
  w4 ls (fun a _ b _=>D1 h e d pz f ws a b)
         (fun a _ b _=>D4 g h e d pz f ws a b) l1:=by
 unfold Y0 w4;rfl
lemma W4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d8} {tt:ℕ} :
  o6 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o6 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma W5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d8} {tt:ℕ} :
  o7 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o7 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 4) zc⟩
abbrev z5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c4 pre) (c4 mid)) (c4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (i9 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) (j0 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (Bool.rec (n2 tt ws) (n3 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma bX (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  E6 m j d (shiftRight d 4) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i3 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o7 m j d (shiftRight d 4) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o6 j d (shiftRight d 4) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o6,o7,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold H7 at h1 | unfold I0 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb
     (first | unfold i9 at h1 | unfold j0 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb
     first | unfold B2 at h2 | unfold B3 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j6] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=y7 j (e0 d false a b) a g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y7 j (e0 d true a b) a g i (f5 ck' f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb
     first | unfold B2 at h3 | unfold B3 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j6] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=y7 j (e0 d false a b) b g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y7 j (e0 d true a b) b g i (f5 ck' f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Y6 at h4 | unfold Y9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i9 at h4 | unfold j0 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hc:=(N2 (e0 d false a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(N2 (e0 d true a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o6 j d (shiftRight d 4) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o7 m j d (shiftRight d 4) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   w4 ls fA fO (f5 ck' ws)=true ->
    (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[N9 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at z
  exact O5 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j1,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j1,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E6
 cases n:beq (b4 ws) j
 . rw[u5];dsimp only;rw[Fe]
   cases ws.filter (fun w=>!m6 (xor j (0|||(0&&&f6 ws)|||e4 ws)) w) with
   | nil =>
    rw[P5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,D8];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D6] at h;exact h) | (rw[A8] at h;exact W4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[A9] at h;exact W5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D6] at h;exact h) | (rw[A8] at h;exact W4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[A9] at h;exact W5 h))
     | cons u3 tl3 =>
      rw[En];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A8] at h;exact W4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A9] at h;exact W5 h)
 . rw[P5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma bW (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  I5 l j e (shiftRight e 4) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i4 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I5
 cases beq (b4 ws) j
 . intro x
   rw[N9 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G6 j e (shiftRight e 4) pz k ws a b y p g i (f5 (fun _=>false) (l8 f)) tt)
    (fun a b y p _ _ g i f tt=>G8 l j e (shiftRight e 4) pz k ws a b y p g i (f5 (fun _=>false) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at x
   refine O5 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G6,G8] at h;simp only[j1] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j6] at hb m;rw[e9] at m
    (first | unfold i9 at h | unfold j0 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6,aq,bc,m1,m2,af,bq]
    first
    | (have hd:=M8 j (e0 e false a b) g i (f5 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=M8 j (e0 e true a b) g i (f5 (fun _=>false) f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[Q0];unfold Z6;refine O5 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e9,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j6] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j6] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold i9 at h1 | unfold j0 at h1);simp only[k6,j1] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
      first
      | (have hd:=N5 j (e0 e false a b) g i (f4 f);simp only[e0,ae,↓reduceIte,j1] at hd;rw[hd] at n)
      | (have hd:=N5 j (e0 e true a b) g i (f4 f);simp only[e0,↓reduceIte,j1] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,j1] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(y8 (e0 e false a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y8 (e0 e true a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,j1] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(y8 (e0 e false a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y8 (e0 e true a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma bY (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  I6 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i4 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z5 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c4 i) (c4 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z5,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb;rw[f3,f3] at h1;(first | unfold i9 at h1 | unfold j0 at h1);simp only[k6,j1] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,j1] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,j1] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold i9 at h4 | unfold j0 at h4);simp only[k6,j1] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I6
 exact O5 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z5,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z5,f3,↓reduceIte] using h))
lemma bK (f i m g e k2:ℕ) (p:ac×g7) :
  k8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u8 i p.2.ws||(u9 f g e (succ (succ k2)) p).any
    (fun q=>k8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold k8 u9;simp only[s,ae,↓reduceIte,aj,an,N8];unfold P6;simp only[e9,P9,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ex f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k8 u9;simp only[s,↓reduceIte,ai,ao,N8];unfold Q1;simp only[e9,P9,Q0,Fd,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g6 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g6 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g6 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g6 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g6 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact bY f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g6 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact bX f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g6 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact bW f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g6 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g6 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Yq (f d g i e k2:ℕ) (ps:W (ac×g7))
  (k:ps.all (fun p=>!u8 d p.2.ws)=true)
  (j:(ps.flatMap (u9 f i e (succ (succ k2)))).all
   (fun q=>!k8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u8 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=bK f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u9 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Eg (g d f h e k2:ℕ) (rs:W g7)
  (j:rs.all (fun s=>!u8 d s.ws)=true)
  (i:(rs.flatMap (fun s=>u9 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!k8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!k8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Yq g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x0 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (d4 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def I2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,c8 x l<=1/\(c8 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q8 pairs w.tt
 hhi:w.hi=q7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n6 lanes.length^^^w.c
lemma n1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d9 M e d w) :
  I2 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p0];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 i g;refine ⟨h1,fun he=>(u0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma cM {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cI]
 . rw[ha.hhi,hb.hhi,cG]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t8 ha.hb.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9,uP (h2 he).1,vP (h2 he).2,cm]
lemma cS {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cQ]
 . rw[ha.hhi,hb.hhi,cO]
 . refine ⟨t8 ha.ha.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,y9 (by rw[bn,cm])]
   . rw[vP h,y9 (by rw[bn,cm])]
lemma cN {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,cJ (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,cH (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,r7,r6]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma bB {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=c8 pz l)
  (v:∀ l < e.length,c8 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d9 M o e w->∀ l < e.length,¬(c8 w.a l=1/\c8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Fc (X6 _) (n1 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Fc (X6 _) (n1 hb).1;have x:a.c < 32^e.length:=(n1 ha).1;have hbc_lt:b.c < 32^e.length:=(n1 hb).1
 have j:=W6 e.length pz (a.c&&&b.c) m (t8 x) (fun l hl=>by
  rw[u4];have:=v l hl;have:=((n1 ha).2 l hl).1;have:=((n1 hb).2 l hl).1;have:=(P8 (by omega:c8 a.c l<=1) (by omega:c8 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i6]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=r5 (t8 ha.ha.1) (t8 hb.ha.1);have k:zc < 32^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (t8 ha.hb.1)
   have f:∀ l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aS h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=r5 (t8 ha.hb.1) (t8 hb.hb.1);have k:zc < 32^e.length:=r5 (t8 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aZ h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Yt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c8 (a.c&&&b.c) l<=c8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u4,p0]
 . exact Zi h1 h2 h3 h4
 . exact Zu h1 h2 h3 h4
lemma cC (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cL (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E1 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bT (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D0 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d9 M e i w)
  (h:i8 (e8 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  d4 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yj (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (cC M e[r].1 e[r].2) (cL M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m7 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m7 (k w hw)] at j;simp[hr] at j
lemma X0 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d9 M d f w)
  (h:i8 (e8 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yk (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E1 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n0 (i w hw)] at g;simp[hr] at g
lemma B0 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 false ws=2^d.length - 1:=by
 have f:=o4 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E1 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n0 (l w hw)] at i;simp[hr] at i
lemma W1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i8 (e8 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E1 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases E1 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases bT M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ei {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[H4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n0 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v8 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Zy,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v8 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w9 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[v8 (h w hw)] at n;simp[hr] at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
lemma W7 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:i8 (e8 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o4 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B0 hp m j h (Nat.le_refl _) (by omega);refine Ei ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m0,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n0 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    W1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ei ws j R S hR hS n q
lemma Zz {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d4 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (d4 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o4 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B0 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m0,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n0 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n0 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n0 e];simp[hi]
 . right;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v8 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v8 e];simp[hi]
lemma Ew {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A5 (2^d.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o4 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B0 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m0,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n0 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i6,i6,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n0 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n0 f];simp[hi,p,o]
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v8 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v8 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v8 e,v8 f];simp[hi]
    . rw[v8 e,n0 f];simp[hi]
    . rw[n0 e,v8 f];simp[hi]
    . rw[n0 e,n0 f];simp[hi]
 unfold A5;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma X1 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i8 (e8 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v0 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=N4 j h;simp[v0,ha]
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
     simp only[e8,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v0,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v0,e9,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[v0,e9,af,beq_eq,i6];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=N4 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v0,e9,hx,t]
lemma Er {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i8 (e8 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x9 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=X1 xd h h1
   cases ws with
   | nil=>simp[v0] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x9,v0] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v0,e9,af,beq_eq] at zw;simp only[x9,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v0] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o4 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 h8,
      za.toNat+o.toNat<=nb.toNat /\
      q4 (e8 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q4 (e8 M) (g2 M) o s1 z2 h8/\h8={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,h8,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,h8,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,h8,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       have zb:=j a (xs ▸ zu x (by simp));simp only[e8,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e8,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x9,e9,af,beq_eq,i0,i6];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x9,e9,af,beq_eq,i0,i6]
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
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c8 w.c l).sum
lemma Za {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n1 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c8 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m9 (e8 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c8 pz l+lb_l+g8 ws l=16+u+k
lemma Zl {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q5 d e k nu2 pz ws) (hle:f<=nu2) :
  q5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q5 avM_fn d k nu pz ws)
  (z0:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[t9 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dy f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ev r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (O9 g (by omega) z)
 have hfc:=Za z2 y hl;omega
lemma Yw {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:g7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o2,i6,bk] using hc
lemma Yx {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:g7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact Yw l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o2,i6,bk] using hc
lemma aE {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:g7),
   c ∈ D9 i j g f sz ls pz ws a (lor d (d4 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v3 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v3,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v3,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o2,e7,i6,bk] using hc
lemma Ff {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Yi {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q5 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=c8 pz l)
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
  q5 y e k nu pz' xb /\
  (z0 < 32^e.length/\∀ l < e.length,c8 z0 l<=30 /\
   c8 z0 l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l):=by
 have g:=n1 j;have h:=n1 n;have zn:a.c&&&b.c < 32^e.length:=t8 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (t8 j.hb.1)
  . exact r5 (t8 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c8 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u4,p0]
  . exact aL h1 h2 h3 h4
  . exact aR h1 h2 h3 h4
 have zg:∀ l < e.length,c8 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u4];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (P8 h1 h2).1
 have zm:=W6 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l9 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Yt j n m
 have d:∀ l < e.length,c8 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=c8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c8 ((pz+(a.c&&&b.c)) - nw.c) l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c8 (a.c&&&b.c) l<=c8 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m9 (e8 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+c8 b.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c8 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c8 a.c l=0/\c8 b.c l=0
  . rcases El av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Eh zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ej zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
  . have zs:c8 a.c l=1\/c8 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u0 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
     . rcases (u0 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bn,cm];exact f a q
         . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aK zz zy).2 zs;rw[u4] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l9 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c8 a.c l+c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Yn {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q5 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=c8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q5 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,c8 z l<=30/\c8 z l=c8 pz l - c8 a.c l):=by
 have g:=n1 zd
 have e:=l9 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m9 (e8 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c8 (pz - a.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c8 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c8 a.c l=0
  . rcases Em (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Eh t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Ek t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c8 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,H1 (y _ zb)];rcases (u0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l9 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma W8 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v3 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v3,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold D9 at h1
    cases hp':A4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t0 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m1,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Z9,g3,A0,k6,m3]
    have p:beq (lor (d4 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m0,m7 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d4 false f) (d4 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d4 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i6,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i6,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d4 false ws|||a.s1=((d4 false f|||d4 false m)|||a.a0)|||a.s0:=by
         rw[y,z3,Y2,o2,<- aQ o];apply aw;intro j;simp only[au,e7]
         cases (d4 false f).testBit j<;>cases (d4 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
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
lemma M9 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=c8 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,c8 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,c8 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l9 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=c8 (pz - δ) l :=
  (t9 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=l9 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=c8 (pz - δ - c) l :=
  (t9 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=l9 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t9 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Eo {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,c8 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,c8 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,c8 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,c8 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,c8 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i6,i0,p0,u4];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma P7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d9 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,c8 w.nc l<=1:=by
 have hc:=n1 hw;have h1:n6 d.length < 32^d.length:=X6 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H6,G3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c8 w.c l<;>decide
lemma Ed {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i6,i0,r3,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i6,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aI {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aJ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma O4 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma N3 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 false (e0 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m0]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 false (e0 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m0,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aI ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,O4 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr]
lemma Yd (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,Y8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma C9 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m6 ((2^e.length - 1)^^^e4 ws) w=false) :
  l5 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=O4 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(e4 ws).testBit r=false->(e4 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=true:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Yd] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=false:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aJ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (O4 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (O4 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m6 (o^^^e4 g) w=false:=by
  unfold m6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e4 ws) f) 0=false->beq (land (o^^^e4 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=false:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H4]
 have zf:g.all (m6 (o^^^e4 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D3 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Dz {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zk {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Dz g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Dz g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zj {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma aO {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=c8 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E6 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (e0 e m a b::a::e5 g i d)=true \/
    l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,c8 a.c l<=1:=⟨(n1 q).1,fun l hl=>((n1 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,c8 b.c l<=1:=⟨(n1 p).1,fun l hl=>((n1 p).2 l hl).1⟩;have hδ_and:=Eo ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (P7 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (P7 q);have hδ_or:=Eo ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (P7 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (P7 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i3 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases u:i3 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n3 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨u,?_⟩;simp only[o6,o7,ae,↓reduceIte];apply g0 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb
     first | unfold H7 | unfold I0
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zx;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) a g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y7 k (e0 e true a b) a g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zv;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) b g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y7 k (e0 e true a b) b g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(N2 (e0 e false a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ed false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(N2 (e0 e true a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ed true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (e0 e m a b::a::e5 g i d)=true \/
     l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i4 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   w4 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[N9 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
  exact N7 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j1,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j1,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E6 M k e (shiftRight e 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold E6
 cases zb:beq (b4 ws) k
 . rw[u5];simp only[Nat.zero_or,Nat.zero_and,r3];rw[Fe]
   cases hf:ws.filter (fun w=>!m6 (k^^^e4 ws) w) with
   | nil =>
    rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D8];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (e0 e m a b::a::e5 g i d)=true \/
        l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m6 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=D3 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m6 (k^^^e4 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[C9 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[C9 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D6,A8];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D8,A9];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Zk ze o (fun w=>!m6 (k^^^e4 ws) w) hf xh;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D6,A8];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D8,A9];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Zj ze o (fun w=>!m6 (k^^^e4 ws) w) hf;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[En];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A9];exact id) v
 . rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma aM {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i4 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I5 M (2^n.length - 1) guard (shiftRight guard 4) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I5
 cases z1:beq (b4 ws) l
 . rw[N9 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G6 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G8 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
   refine N7 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G6 | unfold G8
    simp only[j1];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;apply g0 g;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=M8 l (e0 guard false a b) i j (f5 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=M8 l (e0 guard true a b) i j (f5 (fun _=>false) f);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[Q0];unfold Z6;refine N7 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=N5 l (e0 guard false a b) i j (f4 f);simp only[e0,ae,↓reduceIte,j1] at hd;rw[<- hd] at p)
      | (have hd:=N5 l (e0 guard true a b) i j (f4 f);simp only[e0,↓reduceIte,j1] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 guard false a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y8 (e0 guard true a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 guard false a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y8 (e0 guard true a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn)
lemma aP (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I6 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c4 j) (c4 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z5 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i3 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases f:i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n3 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨f,?_⟩;simp only[z5,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold I6
 exact N7 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z5,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z5,f3,↓reduceIte] using hd⟩)
lemma aH {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=c8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u8 target st0.ws||(u9 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w6];exact ble_eq.mpr t
 cases nb
 . unfold k8 u9;simp only[ae,↓reduceIte,aj,an,N8];unfold P6;simp only[g3,A0,P9,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[w6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ex M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k8 u9;simp only[↓reduceIte,ai,ao,N8];unfold Q1;simp only[g3,A0,P9,Q0,Fd,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w6] at s
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at i;cases i
           have x:succ (g6 st0.ws) < succ (k+2):=by rw[w6];omega
           rcases d with hb | hu
           . left;exact aP M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact aO (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact aM (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma bE {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d9 M n f w)
  (xx:q5 xh f (k+3) nb.toNat pz ws)
  (ue:n4 (e8 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:g7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d4 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i4 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i4 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v3 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q5 xh f (k+2) nb'.toNat c.pz c.ws /\
    n4 (e8 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n9 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=N4 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,16<=c8 pz l :=
   (t9 f.length pz xx.1).mp (D2 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i8 (e8 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A3 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A3;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=W7 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B0 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n9 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n4 (e8 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q5 xh f (k+2) nu_out c.pz c.ws /\
        n4 (e8 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n9 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t0 M z ws=true :=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i3 ls a.tt b.tt z=true:=cK ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n6 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact cM zg xc
      . subst zw;exact cS zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Yi (nw:=nw) e zg xc zw rfl hz' ze (Zl xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q5 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D2 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[t9 f.length zd zn];intro l hl;have yq:=(t9 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c8 zi l<=c8 zd l:=by
       rw[zq];have zt:=n1 zg;have xq:=n1 xc
       have uu:∀ j < f.length,15<=c8 zd j:=by
        intro j hj;have hq:c8 zd j+c8 nw.c j=c8 pz j+c8 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n1 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l9 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l9 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,z3,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold k4
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i6,<- zw] using un
      have hfr':(if e then n3 M z ws else n2 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ym uq
       . exact Yv uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=bB vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e7 d nw|||d4 d r:=by
       rw[zz,i6,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>4=n6 f.length:=Zm f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i6,r3] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||d4 d r) z0=true:=by simpa[beq_eq,o2] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) z0||beq (lor (d4 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Zz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Yx l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    . have yd:d4 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact X0 hp yb uz
         | true=>simp at hnb0
       . exact B0 hp yf yb uz va (beq_eq.mp xz)
      have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Yp zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d4 false m=z0:=fun m _ u zh =>
       X0 hp u (zh ▸ n9 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n9 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t0 M z ws=true :=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A4 ls a.tt z=true:=bV ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact cN (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=Yn (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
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
     have zf:zi&&&gd=gd:=D2 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[t9 f.length (pz - a.c) zn];intro l hl;have yq:=(t9 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n1 zg
        have ub:=l9 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 false m=z0:=X0 hp u (zh ▸ xs)
     have zz:lor (lor 0 (d4 false l0)) (d4 false t)=d4 false r:=by
      simp[r,z3]
     have vk:⟨z,zi,m⟩ ∈ D9 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r t:=by
      unfold D9;have hpor':A4 ls a.tt (xor M a.tt)=true:=by simpa[r3,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t0 M (xor M a.tt) ws=true:=by simpa[r3,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d4 false l0)) (d4 false t)) a.a0 =
        e7 false nw|||d4 false r:=by
       rw[zz,i6,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||d4 false r) z0=true:=by simpa[beq_eq,o2] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||d4 false r) a.s0) z0=true:=by
         rw[beq_eq,i6,<- yi,o2,o2];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(d4 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(d4 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (d4 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v3 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v3 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aE l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Eu {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   q5 avM_fn lanes k nb.toNat pz ws ->
   n4 (e8 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=N4 e d
  cases nb<;>simp[k8,w3,Fk,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k8 w3;simp only[ae,↓reduceIte];exact X1 e (n9 d) f
   . unfold k8 w3;simp only[↓reduceIte];exact X1 e (n9 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k8 w3;simp only[ae,↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
    . unfold k8 w3;simp only[↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=c8 pz l :=
     (t9 lanes.length pz j.1).mp (D2 t e m j (n9 d) f)
    apply aH (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*x6 tt rest
def x7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*x7 tt rest
lemma Zd (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e)/32 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Ze (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e)/32 =
       x7 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma H9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=31) :
  f7 ws < 32^d.length /\
  ∀ l < d.length,c8 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,P4],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n1 k
  have j:=W6 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c8 (w.c+f7 e) l=c8 w.c l+g8 e l /\
   c8 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i7:ℕ:=36
def c9:ℕ:=68719476735
def g4:ℕ:=2533013106
lemma bU:c9=2^i7 - 1:=by decide +kernel
lemma z4 (r:ℕ):c9.testBit r=decide (r < i7):=by
 rw[bU,ax]
def Fq:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dI (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y0:W (W ac):=Fq.map dI
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Dg (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (Dg M)
def E4 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q8 e w.tt)&&beq w.hi (q7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x6 w.tt d)&&beq w.b (x7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n6 d.length) w.c)
def F8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q8 e w
 let hi:=q7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x6 w d
 let b:=x7 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u6:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u6 xs d else u6 xs (x::d)
lemma P3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:E4 M e d w=true):d9 M e d w:=by
 unfold E4 at h;simp only[ah,cj,beq_eq,i0,i6,r3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zd w.tt d
 . rw[hb];exact Ze w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w8 (J.map fun w=>w.getD i false)
lemma aV (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v9 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Z0,aV]
lemma Z5 {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Z4 {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma aX {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma aW {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fi (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Aa {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v9,v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[aX (by rw[hl _ (Z5 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Z4 (cy h)]
lemma bG {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v9,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Z5 h)];exact hi)
 . rw[Z4 (cy h)];rfl
lemma cB {J:W (W ac)} (hN:J.length=i7) (i r:ℕ) (hr:i7<=r) :
  (g5 J i).testBit r=false:=by
 rw[v9,Z4 (by omega)];rfl
lemma Fo {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=false):x&&&c9=x:=by
 apply aw;intro r;rw[ar,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
lemma Fr {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=false):x|||c9=c9:=by
 apply aw;intro r;rw[au,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
def Ac (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x8 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i7<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=aW (w:=J.getD r []) (g:=g);rw[hl _ (Z5 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ft:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w5 (gs:W Gate):ℕ:=(gs.filter fun g=>Ft g.op).length
lemma Yg (C:Circuit):w5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma bI {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i7) (av:ad ℕ) (d:∀ i,j9 c9 av (g5 J i))
  (g:Gate) (hg:Ac g) :
  ∃ z,(j9 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c9 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=cB hN;have m:∀ r,i7<=r->c9.testBit r=false:=fun r hr=>by rw[z4];simp;omega
 have hmk':∀ r,r < i7->c9.testBit r=true:=fun r hr=>by rw[z4];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fo (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fo (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fr (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fr (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I3 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma bM (gs:W Gate) :
  ∀ J,I3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[I3]
 | cons g gs ih=>intro J;show I3 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma bN (gs:W Gate) (hg:∀ g ∈ gs,Ac g)
  (m:g4≠0) (l:g4≠c9) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i7 ->
   (∀ i,j9 c9 av (g5 J i))->∀ o,g5 (I3 gs J) o=g4 ->
   k7 (e8 c9) (g2 c9) g4 gs.length (w5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=bI hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i7:=by simp[hN]
  have e:w5 gs<=w5 (g::gs):=by
   unfold w5;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c9 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Aa hl g hi];exact d i
    exact inl (B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w5 (g::gs)=w5 gs+1:=by
     unfold w5;rw[List.filter_cons,ite_eq_left (by simp[Ft,j])];simp
    have h:w5 (g::gs) - 1=w5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cT:y0.length=i7:=by decide +kernel
lemma Fs:∀ w ∈ y0,w.length=12:=by decide +kernel
lemma G7:g4≠0/\g4≠c9/\g4&&&c9=g4:=by decide +kernel
lemma cF:(List.range 12).all (fun i =>
 let x:=g5 y0 i
 beq x 0||beq x c9||(a3.map (fun u=>land u c9)).contains x)=true:=by decide +kernel
lemma cE:w8 (Fq.map (fun p=>(2533013106:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def O8 (i j w:Nat):Nat:=M7 (Nat.pow 2 i) fun pi=>M7 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q22 (i j w:Nat):O8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold O8;rw[Ah,Ah,Q4,Q4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zq (i j w k:Nat) :
  (O8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q22]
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
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>O8 i j (m8 xs w)
def Y3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Y3 xs)
lemma G5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m8 xs w).testBit k=w.testBit (Y3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Zq i j _ k).trans (ih _)
lemma Zo (xs:W (Nat×Nat)):Function.Injective (m8 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Y3 xs).surjective k;simpa only[G5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zn (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a&&&b)=m8 xs a&&&m8 xs b:=by
 apply aw;intro j;simp only[G5,ar]
lemma Zw (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a|||b)=m8 xs a|||m8 xs b:=by
 apply aw;intro j;simp only[G5,au]
lemma Zp (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a^^^b)=m8 xs a^^^m8 xs b:=by
 apply aw;intro j;simp only[G5,ay]
lemma Zf (xs:W (Nat×Nat)):m8 xs 0=0:=by
 apply aw;intro j;simp[G5]
lemma Yr (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e8 m) (g2 m) g k nu s ->
  k7 (e8 (m8 xs m)) (g2 (m8 xs m))
   (m8 xs g) k nu (s.image (m8 xs)):=by
 let f:=m8 xs;have fi:Function.Injective f:=Zo xs;have z0:f 0=0:=Zf xs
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
      . exact bh.mpr (inl (Zn xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Zw xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zp xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l7 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (l7 M A)
def z9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z9 xs (am/2) else z9 xs (am/2)
def B (am:ℕ):W ℕ:=z9 a3 am
lemma Zh {M k:ℕ} (h:c5 M k):V M a3 k:=h
lemma Es {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma bQ {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l7 M A ⊆ l7 M A':=by
 intro x hx;simp only[l7,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ec {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (D5 hb (bQ h))
lemma Yy {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Ec (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma O7 (L:W ℕ):∀ (am a:ℕ),a ∈ z9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z9] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Yh (am:ℕ) {M k:ℕ} (h:c5 M k):V M (B am) k :=
 Ec (fun a ha=>O7 a3 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma W0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma aG (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l7,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t1 M d (List.range i7)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u6 raw []).map (F8 e f)
def x5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (E4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a7 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma a9 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:a7 M g h K f=true) :
  d6 M d e i g h K f=true:=by
 unfold d6;unfold j2 at hb;unfold a7 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma aB (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x5 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t1 M d (List.range i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fh:∀ (xs d:W ℕ) (y:ℕ),y ∈ u6 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u6]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[u6,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u6,ite_eq_right hc,ih,aN,aN];tauto
lemma aC:∀ (xs d:W ℕ),d.Nodup->(u6 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[u6,ite_eq_left hc];exact ih d h
  . rw[u6,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma dH (d e:W (ℕ×ℕ)) (w:ℕ):(F8 d e w).tt=w:=rfl
lemma bJ (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (F8 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,dH]
lemma Fl (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l6 M d e A).map J.tt =
   u6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 bJ _ _ _
lemma bH {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E4 M d e (F8 d e y)=true:=by
 unfold E4 F8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fj {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ l6 M d e A) :
  ∃ x ∈ A,w=F8 (t1 M d (List.range i7)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[l6,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fh _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Y1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=true) :
  x5 M d f j g i K e (l6 M d e A) A=true:=by
 rw[aB,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fl];exact aC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fj hw;exact bH (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l6 M d e A).map J.tt).contains (land x M))=true
   rw[Fl]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fh _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fj hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=bS ha hl
lemma Zg {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Yb {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (D5 (O9 (Ea (n9 d)) f (le_refl 1)) hS)
lemma Fg {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x5 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t1 M d (List.range i7)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  P3 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n9 hpor'
 have zt:l.length<=K+1:=by
  have:=o4 htr';rw[bR za,cb] at this;omega
 have xn:=N6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H9 j (by omega)
 have zb:=l9 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q5 (fun M'=>l7 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact D2 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D0 v j htr';rw[hl,z7] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x0 zv m o K l=true:=by
  unfold x0;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D0 v j htr'
    . simp only[ai];exact B0 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact W7 v za j htr' t h
    . rfl
 have zw:I4 M zu l=true:=by
  simp only[I4,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Ys {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x5 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:x0 zn o j K f=true ->
   !k8 M d ze zn o K true 0 (sub j (f7 f)) f=true) :
  U M A K A:=by
 unfold x5 at zt
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t1 M d (List.range i7)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g4&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xc,?_⟩
  . rw[zb];intro he;simp[he] at xk
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xo x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xf:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xn:=xo u z1;rw[zf] at xn;exact decide_eq_true xn
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>P3 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l7,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=n9 hpor'
 have zu:f.length<=K+1:=by
  have:=o4 htr';rw[bR g,cb] at this;omega
 have xh:=N6 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=H9 m (by omega)
 have zc:=l9 e.length (l4 K e) (f7 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q5 (fun M'=>l7 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l7 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f7 f)&&&o=o:=by
  rw[zj];exact D2 (avM_fn:=fun M'=>l7 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D0 r m htr';rw[hl,z7] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i7
      . by_cases za:M.testBit b=true
        . have xw:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:x0 zn o j K f=true:=by
  unfold x0;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact D0 r m htr'
    . simp only[ai];exact B0 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact W7 r g m htr' z h
    . rfl
 have h1:=Eu (avM_fn:=fun M'=>l7 M' A) xm xl r v K true 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k8 M d ze zn o K true 0 (j - f7 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma x4 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (l6 M d e A)),l6 M d e A⟩]:W g7).all
   (fun s=>!k8 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Ys (Y1 k) hL (fun _=>by simpa using i)
lemma Yu {K m:ℕ}
  (d:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (h:U c9 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n4 (e8 c9) (g2 c9) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp d x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g4&&&c9=g4:=G7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Yy h h'
lemma b7 (am:ℕ) {M k:ℕ} (h:c5 M k):V M (B am) k:=Yh am h
lemma b6 {M k:ℕ} (h:c5 M k):V M a3 k:=h
lemma d5 {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma c7 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=aG w hA h1 h2
lemma c6 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Zg e h
lemma t5 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Yb d h
lemma j8 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=W0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def Q2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Q2 M A<->x ∈ l7 M A:=by
 simp only[Q2,l7,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m8 xs M) M'&&beq (m8 xs (land g4 M)) (land g4 M')&&(Q2 M A).all (fun x=>(Q2 M' A').contains (m8 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Yr xs M (g4&&&M) k 1 (l7 M A) hb;rw[hM,hT] at hb';apply h;apply D5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Dx.mp (e x (Dx.mpr hx))
lemma X8:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z9
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (O7 xs (m/2) x e),X8 xs (m/2) d.2⟩
  . exact X8 xs (m/2) d.2
def h7 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c9) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma i1 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (z1:a3.Nodup)
  (d:h7 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c9 (B m) K (B m):=by
 unfold h7 at d;simp only[ah,cj,beq_eq,ble_eq,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&c9=g4:=G7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp p x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l7,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n9 k
 have g:∀ t ∈ (B m).toFinset,j9 M_sub (l7 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Dy j z0 z zs 1 (B m).toFinset (l7 M_sub (B m)) y g;have q:(B m).Nodup:=X8 a3 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=true)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=true)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (O9 z2 e (le_refl 1))
def D7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W g7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (d4 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W g7)
       (Bool.rec (motive:=fun _=>W g7) []
        (D7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W g7) []
       (M7 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W g7) []
         (M7 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W g7) []
           (D7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=D7 h e K g M d (E5 true d) 0 f 0 []
lemma bF (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma bO {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma W2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=false:=by
 rw[m0];simp only[List.any_eq_false];intro w hw;have h1:=bO (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Eb {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d9 M d f w) (h:d4 false ws=2^d.length - 1) :
  d4 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m0,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m0,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[W2 g r i,ax];simp[hr]
lemma Dv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:d4 true (l1++l2)=2^d.length - 1) :
  lor (d4 true l1) (d4 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m0,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw[m0,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[W2 h r j,W2 g r j,ax];simp[hr]
lemma Zc {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W J} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=N6 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H9 n (by omega);have j:=H9 m (by simp at t;omega)
 have i:=l9 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l9 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t9 d.length _ i.1] at hg;rw[t9 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dw {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   I4 M zb (d.reverse++l2)=true ->
   x0 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:g7) ∈
    D7 (2^e.length - 1) (f8 lanes.length) K zb M ws (E5 true ws)
     d.length (l4 K lanes - f7 d.reverse) (d4 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x0 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb o hnc
  unfold D7
  have zi:(!d.isEmpty&&beq (d4 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d4 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:g7) ∈
   Bool.rec (motive:=fun _=>W g7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d4 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x0 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:d4 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb zm hnc
  rw[bD true (w::ws)];unfold D7;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true d.reverse) (d4 true ws)=2^e.length - 1 :=
    Dv hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e lanes x:=fun x hx=>by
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
    rw[be,bF];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Zc zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d4 true d.reverse) w.s1=d4 true (w::d).reverse:=by
    rw[be,z3];change (d4 true d.reverse)|||w.s1=(d4 true d.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::d).reverse) (d4 true ws)=2^e.length - 1:=by
    apply Dv hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Ah,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Zx {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x5 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(u7 zf k g K zr M m).all
   (fun s=>!k8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x5 at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t1 M e (List.range i7)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Y5 M e (List.range i7)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>P3 (zd w hw);apply Fg zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:g7) ∈ u7 zf k g K zr M m:=by
  unfold u7;rw[zi,r,t]
  have h1:=Dw xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,d4] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n9 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o4 htr';rw[bR zj,cb] at this;omega
 have x1:=N6 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H9 zg (by omega)
 have y:=l9 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q5 (fun M'=>l7 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l7 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Eu (avM_fn:=fun M'=>l7 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !k8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u7 j f h K k M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Zx (Y1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 W0 (c0 k hL i)
lemma m5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,c5 p.1 (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e a3)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  c5 M K :=
 Es (d7 k (fun p hp=>Zh (hL p hp)) i)
abbrev w7 (cell target ngoal m60 guard k:ℕ) (s:g7):ac :=
 !k8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Fu (cell target ngoal m60 guard k:ℕ) (q:ac×g7):ac :=
 !k8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u7 M60 GD BI K req M (l6 M T L A)).all (w7 M T NG M60 GD K)
lemma bA {K u t:ℕ} {masks:W ℕ}
  (z1:d6 c9 g4 t u 0 0 K []=true)
  (v:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (z0:(u7 u 0 0 K [] c9 (l6 c9 g4 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c9 (B m) K (B m)) :
  c5 c9 K:=by
 have d:=Y1 (A:=a3) z1;have z:=d;unfold x5 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t1 c9 g4 (List.range i7)
 have k:∀ w ∈ l6 c9 g4 [] a3,d9 c9 r [] w :=
  fun w hw=>P3 (g w hw)
 apply Es;apply W0;apply Fg z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l6 c9 g4 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:g7) ∈
   u7 u 0 0 K [] c9 (l6 c9 g4 [] a3):=by
  unfold u7
  have h1:=Dw (lanes:=[]) z2 (fun _ h=>by cases h)
   (l6 c9 g4 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l4] using y)
  rw[q];simpa[f7,d4,f8,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Yu v (every m hm) zs hz hp
lemma h9:a3.all (fun x=>(Nat.land x c9==x)&&(x != 0)&&(x != c9))=true:=by decide +kernel
lemma i2:a3.Nodup:=by decide +kernel
lemma t5w {M K K':ℕ} {A:W ℕ} (d:W ℕ) (hle:K≤K') (h:V M A K'):U M A K d:=fun zs S hl hS hd e=>t5 d h zs S (Nat.le_trans hl hle) hS hd e
abbrev a6 (a b:W ℕ):Bool:=a.all (fun x=>b.contains x)
abbrev a8 (a:W ℕ) (w:ℕ) (b:W ℕ):Bool:=a.all (fun x=>x==w||b.contains x)
lemma b3 {α:Type} {P:α->Prop} {a b c d:α} {l:W α} (ha:P a) (hb:P b) (hc:P c) (hd:P d) (hl:∀ x ∈ l,P x):∀ x ∈ a::b::c::d::l,P x:=I ha (I hb (I hc (I hd hl)))
lemma b8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (hj:j2 M c f i=true) (ha:a7 M e g K d=true) (hl:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:a5 M c f i e g K [] d A=true):V M A K:=d7 (a9 hj ha) hl h
abbrev b9:=63
abbrev cP:=4032
abbrev cU:=0x3f000
abbrev cV:=0xfc0000
abbrev cW:=0x3f000000
abbrev cY:=0x41041041
abbrev cZ:=0x82082082
abbrev dg:=0x104104104
abbrev dh:=0x208208208
abbrev di:=0x410410410
abbrev dj:=0x820820820
abbrev dk:List (ℕ×ℕ):=[]
abbrev yX:=79059
abbrev yY:=0x3ffff
abbrev yZ:=95703
abbrev y3:=B 3838
abbrev y4:=0xfffffffff
abbrev y5:=0xc40c71c40
abbrev zA:=B 2015
abbrev zB:=0xe00038e38
abbrev zC:=0x1c71c0
abbrev zD:=B 4087
abbrev zE:=0x183040
abbrev zF:=0x44180
abbrev zG:=0xfffff
abbrev zH:=0xd340340
abbrev zI:=B 3839
abbrev zJ:=0xd34034d
abbrev zK:=0x4300240
abbrev zL:=0x904010d
abbrev zM:=0x7ffffffff
abbrev zN:=0xa40a40a69
abbrev zO:=0xe40e79e79
abbrev zP:=0xe29670
abbrev zQ:=0xe40050809
abbrev zR:=0x7ffffffffffffffffffffffff
abbrev zS:=[(y5,9),(zB,9),(zN,8)]
abbrev zT:=0x25000965
abbrev zU:=B 4094
abbrev zV:=0x4000060
abbrev zW:=0x21000905
abbrev zX:=0x2d000b6d
abbrev zY:=0x4000260
abbrev zZ:=0x2900090d
abbrev Ai:=0xffffffff
abbrev Aj:=B 2031
abbrev Ak:=B 4031
abbrev Al:=0x25025965
abbrev Am:=B 4030
abbrev An:=0x4021060
abbrev Ao:=0x21004905
abbrev Ap:=0x25940965
abbrev Aq:=0x2c000b2c
abbrev Ar:=0x2cb00b2c
abbrev As:=0x4b00220
abbrev At:=0x2800090c
abbrev Au:=0x29a40a69
abbrev Av:=B 2047
abbrev Aw:=0x75a5d42c86856c3142600
abbrev Ax:=0x2db40b6d
abbrev Ay:=0x4b00260
abbrev Az:=0x2904090d
abbrev AA:=0x7fffffffffffffff
abbrev AB:=[(zX,9),(Ap,9),(Ar,9),(Au,8)]
abbrev AC:=0x84210
abbrev AD:=0x94631
abbrev AE:=0x2db6db6d
abbrev AF:=0x4b29260
abbrev AG:=0x2904490d
abbrev AH:=0xfffffffffffffffffffffffff
abbrev AI:=0x5d75c0
abbrev AJ:=B 3959
abbrev AK:=0x583440
abbrev AL:=0x54180
abbrev AM:=0xd75d40
abbrev AN:=B 2039
abbrev AO:=0x5d344d2c7
abbrev AP:=0x25965000
abbrev AQ:=B 4091
abbrev AR:=0x25965940
abbrev AS:=B 2043
abbrev AT:=0x4921040
abbrev AU:=0x21044900
abbrev AV:=0x5d148e50c74b608686
abbrev AW:=0x1c7007
abbrev AX:=0x183002
abbrev AY:=0x44005
abbrev AZ:=0x596580
abbrev A6:=B 3071
abbrev A7:=B 3069
abbrev Ba:=0x31c71c40
abbrev Bb:=45771
abbrev Bc:=B 3967
abbrev Bd:=0x4c04d3
abbrev Be:=B 4093
abbrev Bf:=0x5c05d7
abbrev Bg:=0x580452
abbrev Bh:=0x40185
abbrev Bi:=0x34d34d00
abbrev Bj:=0x75c71a5d47537125d149040e40b50a4086875c64444023812c0
abbrev Bk:=0x35d75d40
abbrev Bl:=0x14d21440
abbrev Bm:=0x21054900
abbrev Bn:=[(AM,9),(AR,9),(Ba,9),(Bi,9)]
abbrev Bo:=0x8c631
abbrev Bp:=0x1c01c7
abbrev Bq:=0x180042
abbrev Br:=B 4029
abbrev Bs:=0x965940
abbrev Bt:=0x35035d40
abbrev Bu:=[(Bi,9),(Bt,9),(AR,9),(AM,9)]
abbrev Bv:=0x9c09e7
abbrev Bw:=0x980062
abbrev Bx:=0x40985
abbrev By:=0x8c08c08e3
abbrev Bz:=0x940965
abbrev BA:=0x5d32c7141
abbrev BB:=0x1c01c01c0
abbrev BC:=0x8027c1780
abbrev BD:=0x9c09c09e7
abbrev BE:=0x80980062
abbrev BF:=0x940040985
abbrev BG:=[(By,8),(Bz,7),(BB,7)]
abbrev BH:=0x9e79c09c0
abbrev BJ:=0x8e075a5d42c8745682641600
abbrev BK:=0x25025025
abbrev BL:=B 4079
abbrev BM:=0x75a6987546936124d148e50c448387306141080
abbrev BN:=0x25025940
abbrev BO:=0x75875469361251148e4cc38b2c84473063823012c0
abbrev BP:=[(BK,7),(BN,7)]
abbrev BQ:=0x5125d150e48c74b608686080
abbrev BR:=[(BK,7),(BN,7),(zT,6)]
abbrev BS:=0x270009e7
abbrev BT:=0x75865160b608387686185602301600
abbrev BU:=0x71c01c7
abbrev BV:=0x238c08e3
abbrev BW:=0x2d02d02d
abbrev BX:=0x4029020
abbrev BY:=0x2900400d
abbrev BZ:=0x1c01c01c7
abbrev B6:=0x8e38c08c0
abbrev B7:=0x9e79c09e7
abbrev B8:=0x86980062
abbrev B9:=0x961040985
abbrev Ca:=[(BD,10),(BH,10),(Ap,9),(BS,9),(BU,8),(BV,8),(BZ,8),(B6,8)]
abbrev Cb:=0x8421084210
abbrev Cc:=0x9ce7394a31
abbrev Cd:=0x2c02cb
abbrev Ce:=0x5545134d24ce48d50c4c94875061c3181200
abbrev Cf:=0x2cb2c0
abbrev Cg:=0x28b240
abbrev Ch:=0x40080
abbrev Ci:=16383
abbrev Cj:=0x1a69a
abbrev Ck:=0x3cc2460c0
abbrev Cl:=0x4d34c0
abbrev Cm:=0x6db6db
abbrev Cn:=0x68b652
abbrev Co:=0x50089
abbrev Cp:=0x7fffffffffffff
abbrev Cq:=[(Cd,7),(Cf,6),(yX,6),(Cj,6),(Cl,6)]
abbrev Cr:=0x1084210
abbrev Cs:=0x139ce72
abbrev Ct:=0xe79e79
abbrev Cu:=0x540555
abbrev Cv:=0x5d7017
abbrev Cw:=0x59340d40a388347306101
abbrev Cx:=29127
abbrev Cy:=0x5d75d7
abbrev Cz:=0x583452
abbrev CA:=0x54185
abbrev CB:=[(Cv,8),(AZ,6),(Cx,6),(zC,6),(yX,6),(Cl,6),(Bp,6)]
abbrev CC:=0x421084210
abbrev CD:=0x4e739ce71
abbrev CE:=0xd75d75
abbrev CF:=0x5d344d2c7141
abbrev CG:=0x1c71c7
abbrev CH:=B 3831
abbrev CI:=0x183042
abbrev CJ:=0x44185
abbrev CK:=0xb40b6d
abbrev CL:=B 2046
abbrev CM:=0x5545d351254e48d48b3095075053830c1200
abbrev CN:=B 3966
abbrev CO:=0x3cf3c
abbrev CP:=0xf7df7d
abbrev CQ:=0xf29670
abbrev CR:=0x5490d
abbrev CS:=0xffffffffffffffffffffffff
abbrev CT:=[(Ct,10),(CE,10),(CK,9),(CO,9)]
abbrev CU:=0x94a31
abbrev CV:=0x25940940
abbrev CW:=0x75a69875775475368b6886876025c12c0
abbrev CX:=[(Bs,6),(BN,6),(CV,6)]
abbrev CY:=0xc71c40
abbrev CZ:=[(Bt,8),(CV,7),(CY,6)]
abbrev C0:=0x71449060e5ca748446
abbrev C1:=0x15015015
abbrev C2:=0x25965
abbrev C3:=0x44d2c7141
abbrev C4:=0x31c71
abbrev C5:=0x35035d75
abbrev C6:=0x14021470
abbrev C7:=0x21014905
abbrev C8:=0xffffffffffffffff
abbrev Da:=[(Bt,8),(C1,7),(zT,6),(C2,6),(C4,6)]
abbrev Db:=0x139ce51
abbrev Dc:=0x75844c1852842022c0
abbrev Dd:=0x3c03cf3c
abbrev De:=0x2cb2cb
abbrev Df:=0x28b242
abbrev Dh:=0x40089
abbrev Di:=0x3cf3c0
abbrev Dj:=0x50e54d309487503381200
abbrev Dk:=0x38038e
abbrev Dl:=0x55355250e48d38c5094883874830c23010c0
abbrev Dm:=0x38e38e
abbrev Dn:=0x38a202
abbrev Do:=0x34034d
abbrev Dp:=0x34d00d
abbrev Dq:=0x3cf3cf
abbrev Dr:=0x38b242
abbrev Ds:=0x4418d
abbrev Dt:=[(Di,8),(Dm,8),(zC,7),(Do,6),(Dp,6),(Cd,6)]
abbrev Du:=0x21084210
abbrev DA:=0x2739ca31
abbrev DB:=0xb6db6d
abbrev DC:=0x279e7000
abbrev DD:=0x238e38c0
abbrev DE:=0x61775665458d60c60a5c84874443423012c0
abbrev DF:=0x9e79c0
abbrev DG:=0x9a3040
abbrev DH:=0x44980
abbrev DI:=0x26026980
abbrev DJ:=0x70071c0
abbrev DK:=0x694653612
abbrev DL:=0x279e79c0
abbrev DM:=0x69a3040
abbrev DN:=0x21044980
abbrev DO:=[(DC,8),(DD,8),(AP,7),(DF,7),(DI,6),(zC,6),(DJ,6)]
abbrev DP:=0x4e7394a31
abbrev DQ:=0x35d75035
abbrev DR:=0x71975875765459375249060e40d44c44b5c87472c64455c47422c0
abbrev DS:=0x2cb0002c
abbrev DT:=0x25940025
abbrev DU:=0x75a69869761475274e68d60c5c8507486141080
abbrev DV:=[(zJ,8),(zH,7),(zT,6),(Aq,6),(DS,6),(DT,6),(Bz,6)]
abbrev DW:=0x4e739ce51
abbrev DX:=0xac0aeb
abbrev DY:=0xa80262
abbrev DZ:=0x40889
abbrev EA:=0x71c71c0
abbrev EB:=0x69969765554e54d50c60b509487385343301200
abbrev EC:=[(AR,8),(EA,7)]
abbrev ED:=0x2db6db40
abbrev EE:=0x6d95535d14cf48e3cd50c74b649608247686
abbrev EF:=0x3c03c03c
abbrev EG:=0x71b75a7186d775469251175068f74e5cc44b7482c65c54447432c2
abbrev EH:=0x2cb2c02c
abbrev EI:=0x75a7577566d55d46d36924d150f44e5ca5484473c65053842032021410c0
abbrev EJ:=0x3cf3c03c
abbrev EK:=0x14f28030
abbrev EL:=0x2801400c
abbrev EM:=0xfffffffffffffff
abbrev EN:=[(EF,8),(EH,7)]
abbrev EO:=0x3cf3cf00
abbrev EP:=0x39e79000
abbrev EQ:=0x7566157547136d25d14904cf6ce60d50c58b5484073c6
abbrev ER:=0x39e79039
abbrev ES:=0x10e29030
abbrev ET:=0x29050009
abbrev EU:=0x75259170c5453c46c0
abbrev EV:=0x3df7df7d
abbrev EW:=0x14f29670
abbrev EX:=0x2905490d
abbrev EY:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev EZ:=[(Bk,10),(C5,10),(Dd,10),(DB,10),(DQ,10),(Ax,10),(Ct,10),(CE,10),(ED,9),(EO,9),(ER,9)]
abbrev E7:=0x42108421084210
abbrev E8:=0x4e7394a5294a52
abbrev E9:=B 3039
abbrev Fw:=0x8e25d640b44a3c9306144
abbrev Fx:=0x3c000f3c
abbrev Fy:=B 3055
abbrev Fz:=0x555540
abbrev FA:=0x59340d34a388287306
abbrev FB:=[(zC,7),(Fz,7),(Cl,6)]
abbrev FC:=0x38038e38
abbrev FD:=0x75b7567146d35925914904cf3ce40d58c40b58a2893484c71c63454c41c3
abbrev FE:=0x1c01c700
abbrev FG:=0x34034034
abbrev FH:=0x14028630
abbrev FI:=0x2801490c
abbrev FJ:=[(Fx,9),(FC,9),(FE,7),(FG,7)]
abbrev FK:=0x9ce31
abbrev FL:=0x6d83cc2460c0
abbrev FM:=0x19659
abbrev FN:=0x1b6db
abbrev FO:=0xc71c71
abbrev FP:=0x35d75
abbrev FQ:=0xd75035
abbrev FR:=0xd21470
abbrev FT:=0x54905
abbrev FU:=[(FO,9),(AM,9),(FP,9),(FQ,9)]
abbrev FV:=0xcc0cf3cc0
abbrev FW:=B 3063
abbrev FX:=0xb2c02c0
abbrev FY:=0xb2c02cb
abbrev FZ:=B 3965
abbrev F0:=0x2280242
abbrev F1:=0x9040089
abbrev F2:=[(Cd,7),(FX,7)]
abbrev F3:=0x39039039
abbrev F4:=B 3067
abbrev F5:=[(Cd,7),(Bb,6)]
abbrev F6:=0xe79039
abbrev F7:=0x5d35914cf58d449407306305184483101
abbrev Ga:=0x38e38038
abbrev Gb:=0x75c75b6d76d65d575371259145040f6cd5cc5894474065454c4483141100
abbrev Gc:=B 4023
abbrev Gd:=[(zC,7),(Bs,7)]
abbrev Gf:=0x31c71031
abbrev Gg:=0x75c7187175d67547134d149060e58d4cc40b3484c71c63454c41c0
abbrev Gh:=[(F3,9),(F6,9),(Ga,9),(Gf,9),(EP,9)]
abbrev Gi:=0x118c631
abbrev Gj:=0x39e79
abbrev Gk:=0x68069a
abbrev Gl:=0x69a69a
abbrev Gm:=0x68a612
abbrev Gn:=0x7ffffff
abbrev Go:=0xe38e38
abbrev Gp:=0xe79e40
abbrev Gq:=0xa69a69
abbrev Gr:=0x50809
abbrev Gs:=[(Gj,9),(FO,9),(Go,9),(Gp,9),(Gq,8),(F6,8)]
abbrev Gu:=0x2528c631
abbrev Gv:=0x19659000
abbrev Gw:=0x71b7187165957146d36124904cf60e58d50c5484073c6
abbrev Gx:=[(Gf,8),(Ga,8),(F6,8),(Gv,7)]
abbrev Gy:=0x35035035
abbrev Gz:=B 3070
abbrev GA:=0x75c75a7175d251145044e68c44b2c87465c54442c2740
abbrev GB:=0x75d01d
abbrev GE:=0x3df7d03d
abbrev GF:=0x14f29030
abbrev GG:=0x2905400d
abbrev GH:=[(ER,10),(Gy,9),(EF,9),(GB,9)]
abbrev GI:=0x94a51
abbrev GJ:=0x31031c71
abbrev GK:=0x75671461359259149040e58c40b58a4c82863454c41c0
abbrev GM:=0x39039e79
abbrev GN:=0x10029670
abbrev GO:=0x29010809
abbrev GP:=0x75d740
abbrev GQ:=0x55459349050d3cc54a3c9388407246383281200
abbrev GR:=0x6db6c0
abbrev GS:=0x7df7c0
abbrev GT:=0x78b640
abbrev GU:=0x3ffffffffffff
abbrev GV:=[(AI,9),(Di,8),(GP,8),(GR,7)]
abbrev GW:=0x94630
abbrev GX:=0x38e38e38
abbrev GY:=0x75c7175957547136d24914904cf5ce44d40c40b58a2893484c71c63454c41c3
abbrev GZ:=0x75c71871675471359149060e5cd58c40b58a4482c7286
abbrev G0:=0x39e40e40
abbrev G1:=0x659019
abbrev G2:=0x39e79e79
abbrev Ha:=B 3007
abbrev Hb:=0x10e29670
abbrev Hc:=0x29050809
abbrev Hd:=[(ER,10),(Ct,10),(GX,10),(GJ,9),(Ba,9),(Ga,8),(G0,8),(G1,7),(Gv,7)]
abbrev He:=0x108421084210
abbrev Hf:=0x14a4e7294631
abbrev Hg:=0x25965025
abbrev Hh:=0x75a6977534d148e68d50c6085c7446141080
abbrev Hi:=0x2db6d000
abbrev Hj:=0x75a6d57535d14cf48e6cd50c68b6085473c6
abbrev Hk:=0xd34d00d
abbrev Hl:=0x3c9388306
abbrev Hm:=0x2db6d02d
abbrev Hn:=0x4b29020
abbrev Ho:=0x2904400d
abbrev Hp:=[(Hg,8),(BW,8),(Hi,8),(EH,8),(Hk,8)]
abbrev Hq:=0xcf3000cf3
abbrev Hr:=0x8e289f8de7dd79c8db89a7196d87d779571465250f68c44b50a3876865c4103442441740
abbrev Hs:=[(zC,7),(Fz,7)]
abbrev Ht:=0x4c04d34c0
abbrev Hu:=0x89f8947ce58d30a788487
abbrev Hv:=0x5c05d75c0
abbrev Hw:=0x80583440
abbrev Hx:=0x540054180
abbrev Hy:=0x5d70175c0
abbrev Hz:=0x716694653612
abbrev HA:=0xcf3033cc0
abbrev HB:=0x8e089e75c75671465361251149044e4cd58c2c8286
abbrev HC:=0x4c00134d3
abbrev HD:=0x89e8967d47935924ce58d30a4884873444c11c0
abbrev HE:=0x5c00005d7
abbrev HF:=0x5c00175d7
abbrev HG:=0x80003452
abbrev HH:=0x540014185
abbrev HI:=[(HC,9),(HE,8)]
abbrev HJ:=[(Bp,7),(Fz,6),(yX,6),(Cl,6)]
abbrev HK:=0x9ce72
abbrev HL:=0x170175d7
abbrev HM:=[(Gy,8),(zT,6),(C4,6)]
abbrev HN:=0x1c70071c0
abbrev HO:=0x81a7d97988147d3792682641600
abbrev HP:=0x9e70279c0
abbrev HQ:=0x86023040
abbrev HR:=0x961004980
abbrev HS:=0x8c00238e3
abbrev HT:=0x8de8d67d479349158d34c48b34a3084874c52c41424c11c0
abbrev HU:=0x9c00279e7
abbrev HV:=0x80023062
abbrev HW:=0x940004985
abbrev HX:=0xd80036db6
abbrev HY:=0x230238e3
abbrev HZ:=0x33000cf3
abbrev Ia:=0x31031031
abbrev Ib:=0x32032c80
abbrev Ic:=0x33033cf3
abbrev Id:=0x12023472
abbrev Ie:=0x21010881
abbrev If:=[(HY,7),(HZ,7),(Ia,6),(Ib,6),(yX,6)]
abbrev Ig:=0x1294a31
abbrev Ih:=0xdf7037df7
abbrev Ii:=0x96023472
abbrev Ij:=0xd61014985
abbrev Ik:=0xfffffffffffffffffffffffffffffffffffffff
abbrev Il:=[(Hq,10),(Hy,10),(HA,10),(HF,10),(HL,10),(C5,10),(BS,9),(HP,9),(HU,9),(HX,9),(Ic,9)]
abbrev Im:=0x4e739ce5294a52
abbrev In:=0xfbe03efbe
abbrev Io:=0x85e6d83cc2460c0
abbrev Ip:=0x33033cc0
abbrev Iq:=0xcf3033cf3
abbrev Ir:=0x92023472
abbrev Is:=0xc61010881
abbrev It:=[(Ic,10),(HA,10)]
abbrev Iu:=0x5c05d75d7
abbrev Iv:=0x80583452
abbrev Iw:=0x540054185
abbrev Ix:=[(HF,10),(Hv,10)]
abbrev Iy:=0x5d70175d7
abbrev Iz:=0x36036db6
abbrev IA:=0xcb2000cb2
abbrev IB:=0x75c8d58947d374f70e64d2ca2c92885055441431024c1
abbrev IC:=0xdb6000db6
abbrev ID:=0x96000432
abbrev IE:=0xd20000984
abbrev IF:=0xc80032c80
abbrev IG:=0x6986155546d369268e60d54c4c9488247506
abbrev IH:=0xd34034034
abbrev II:=0xdb6036db6
abbrev IJ:=0x96022432
abbrev IK:=0xd20014984
abbrev IL:=[(Iz,10),(IC,9),(IF,7),(IH,7)]
abbrev IM:=0x9ce30
abbrev IN:=0x5d70005d7
abbrev IP:=0x89f89e89d7dc81b79a7197587d779571465251168c50a3c83876865455443c30c23c16c0
abbrev IQ:=0xb00b2c
abbrev IS:=0x35000d75
abbrev IT:=0x71b6d86176cb54a509246685504203200
abbrev IU:=0x540555540
abbrev IV:=0x8a081e89b81a7986d65956d060e68c54a409488506383302280
abbrev IW:=0x540555555
abbrev IX:=0x501450
abbrev IY:=0x540054105
abbrev IZ:=0x3fffffffffffff
abbrev I9:=0xdc0000df7
abbrev Ja:=0xdf7000dc0
abbrev Jb:=0xdf7000df7
abbrev Jc:=0x96000472
abbrev Jd:=0xd61000985
abbrev Je:=[(IN,9),(Hq,9),(IC,9),(IS,8),(I9,8),(Ja,8)]
abbrev Jf:=0x25294631
abbrev Jg:=0xcc0033cf3
abbrev Jh:=0x8e289f8de8d68947d379259149044e4cd34c40b30a2c8487306285284142581400
abbrev Ji:=0xc71031031
abbrev Jj:=0x8e289e8dd89c8db89a795754712449408306545504143102480
abbrev Jk:=0xc71031c71
abbrev Jl:=0x10021470
abbrev Jm:=0xc61010801
abbrev Jn:=0xffffffffffffff
abbrev Jo:=[(GJ,9),(Ji,8)]
abbrev Jp:=0xd75035035
abbrev Jq:=0x14021030
abbrev Jr:=0xd61014005
abbrev Js:=0xd75035d40
abbrev Jt:=B 2943
abbrev Ju:=[(II,11),(Jb,11),(HA,10),(Iz,10),(Jg,10),(HL,10),(Jk,10),(GJ,9),(Jp,9),(Js,9)]
abbrev Jv:=0x2108421084210
abbrev Jw:=0x2739ca5294a31
abbrev Jx:=0x270279c0
abbrev Jy:=0x27027027
abbrev Jz:=0x7566946536124d148e58d50c44a388347306144101080
abbrev JA:=0x270279e7
abbrev JB:=0x6023062
abbrev JC:=0x21004985
abbrev JD:=[(Al,9),(Jx,8),(Jy,8)]
abbrev JE:=0x64c3876862c2441740
abbrev JF:=0x555015
abbrev JG:=0x59340e408387306101
abbrev JH:=0x540555015
abbrev JI:=0x501010
abbrev JJ:=0x540054005
abbrev JK:=0x9c00009e7
abbrev JL:=0x1c70001c0
abbrev JM:=0x9e70009e7
abbrev JN:=0x86000062
abbrev JO:=0x961000985
abbrev JP:=[(BS,9),(JK,8),(JL,7)]
abbrev JQ:=0x9e70279e7
abbrev JR:=0x86023062
abbrev JS:=0x961004985
abbrev JT:=[(JA,10),(JM,10)]
abbrev JU:=0xbae02ebae
abbrev JV:=B 3583
abbrev JW:=0x68001a69a
abbrev JX:=0xc80032cb2
abbrev JY:=0x8e289f8d68947d35925914904cd34b34a4084873462852842c2581140
abbrev JZ:=0x3aeba
abbrev J0:=0xe8003aeba
abbrev J1:=0x8002a632
abbrev J2:=0xe00010888
abbrev J3:=[(JW,9),(JX,9),(zB,9),(JZ,9)]
abbrev J4:=0xdc0df7dc0
abbrev J5:=0x80da3440
abbrev J6:=0xd40054980
abbrev J7:=0x79e01e79e
abbrev J8:=B 3579
abbrev J9:=0x79e01e780
abbrev Ka:=0xbae000bae
abbrev Kb:=0x85e6d82460c0
abbrev Kc:=B 3551
abbrev Kd:=B 4063
abbrev Ke:=0xeba03ae80
abbrev Kf:=0x965000965
abbrev Kg:=0x961000905
abbrev Kh:=0xd75000d75
abbrev Ki:=0x14000470
abbrev Kj:=0xd61000905
abbrev Kk:=0xf3c000f3c
abbrev Kl:=B 3549
abbrev Km:=B 2527
abbrev Kn:=B 3550
abbrev Ko:=0x9602a632
abbrev Kp:=0xf2801498c
abbrev Kq:=B 3547
abbrev Kr:=[(J9,10),(Ka,10),(zB,9),(Ke,9),(Kk,9)]
abbrev Ks:=0x139ce52
abbrev Kt:=0x3c03cf
abbrev Ku:=0xe38038e
abbrev Kv:=0x6da6d96d665555459369264a5494875462442035010c0
abbrev Kw:=0xf3c03c0
abbrev Kx:=0xf3c03cf
abbrev Ky:=0x6380242
abbrev Kz:=0x904018d
abbrev KA:=[(Kt,8),(BU,8),(FY,8),(zJ,8),(Ku,8),(Kw,8)]
abbrev KB:=0x2318c631
abbrev KC:=0x2bac0aeb
abbrev KD:=0x75a5d42c86856c3142641600
abbrev KE:=0x2db40b40
abbrev KF:=0x75a6176957547535d26ce68d60c30b3094885c75422c1240
abbrev KG:=[(Ap,9),(CK,8),(zJ,8),(KE,8)]
abbrev KH:=0x8c630
abbrev KI:=0x2e000bae
abbrev KJ:=0x75b6da6d865168e38c30b689308387606185603302301040
abbrev KK:=0x2fbc0bef
abbrev KL:=0x6b80262
abbrev KM:=0x2904098d
abbrev KN:=[(Kx,10),(KC,10),(Ax,10),(BS,9),(KI,9),(Kt,8),(CK,8),(KE,8),(Kw,8),(Bp,7)]
abbrev KO:=0x2939ce7294631
abbrev KP:=0x2fbefbef
abbrev KQ:=0x6bab262
abbrev KR:=0x2904498d
abbrev KS:=0x279c09e7
abbrev KT:=0x6980062
abbrev KU:=0x21040985
abbrev KV:=0x65760b487685501200
abbrev KW:=[(DF,8),(DD,8),(EA,8),(AR,8)]
abbrev KX:=0x279e79e7
abbrev KY:=0x69a3062
abbrev KZ:=0x21044985
abbrev K0:=[(KS,10),(DL,10)]
abbrev K1:=[(BN,7),(AP,7),(zC,6),(CV,6)]
abbrev K2:=0x9ce52
abbrev K3:=[(JA,10),(DL,10)]
abbrev K4:=0x6d96156d455365264e60d54c4c9248487506
abbrev K5:=0xf3cf3c0
abbrev K6:=0x638b240
abbrev K7:=0x9044180
abbrev K8:=[(Kw,8),(FX,7),(zH,7),(zC,6),(DJ,6)]
abbrev K9:=0x139ca51
abbrev La:=0xf3cf00f
abbrev Lb:=0x638b002
abbrev Lc:=0x904400d
abbrev Ld:=0x70001c7
abbrev Lf:=0xf0003cf
abbrev Lg:=0x6000242
abbrev Lh:=0x900018d
abbrev Li:=[(Ku,7),(Lf,7),(FX,6),(zH,6),(Bp,6)]
abbrev Lj:=0xd34d34d
abbrev Lk:=0x4309240
abbrev Ll:=0x904410d
abbrev Lm:=0xf3cf3cf
abbrev Ln:=0x638b242
abbrev Lo:=0x904418d
abbrev Lp:=[(K5,10),(La,9),(Kx,9),(Lj,9)]
abbrev Lq:=0x2c02cb2c
abbrev Lr:=0x2cb2cb2c
abbrev Ls:=0x4b28220
abbrev Lu:=0x2800490c
abbrev Lv:=[(Lq,9),(EH,8)]
abbrev Lw:=0x279e7027
abbrev Lx:=0x69a3022
abbrev Ly:=0x21044005
abbrev Lz:=0x2ebaeb80
abbrev LA:=0x75b6d86175d565455249144f74e5cd3cc48b3096084872c52422011c0
abbrev LB:=B 3775
abbrev LC:=B 3711
abbrev LD:=[(Lm,11),(Hm,10),(DL,10),(Ax,10),(Lr,10),(Al,9),(La,9),(Lz,9)]
abbrev LE:=0x9ce7294a51
abbrev LF:=B 4015
abbrev LG:=B 3567
abbrev LH:=0xe38e380
abbrev LI:=0x6da6d96946d24cf48e54d68c389507646503381200
abbrev LJ:=0x2baebac0
abbrev LK:=0x2b000aeb
abbrev LL:=0x2b02baeb
abbrev LM:=0x202b262
abbrev LN:=0x29000889
abbrev LO:=0xaebaeb
abbrev LP:=0xaab262
abbrev LQ:=0x29a69a69
abbrev LR:=0xa29260
abbrev LS:=0x29040809
abbrev LT:=0x2baebaeb
abbrev LU:=0x2aab262
abbrev LV:=0x29040889
abbrev LW:=[(KC,9),(LJ,8),(LL,8),(LO,8),(LQ,8),(HY,7)]
abbrev LX:=0x2518c630
abbrev LY:=0x1e00079e
abbrev LZ:=0x1e78079e
abbrev L0:=0x16780612
abbrev L1:=0x800018c
abbrev L2:=0x2ebae02e
abbrev L3:=0x75c5d655459365168f6ce70d44a3c93883471440c2101
abbrev L4:=B 3565
abbrev L5:=B 3311
abbrev L6:=B 3566
abbrev L9:=B 3563
abbrev Ma:=[(Lq,9),(Ar,9),(LH,9),(LT,10),(L2,9)]
abbrev Mb:=0x1394e73
abbrev Mc:=0xd40d75
abbrev Md:=0x35d40d40
abbrev Me:=0x75c75a71875775475370b7087076846025c12c0
abbrev Mf:=0x35d40d75
abbrev Mg:=0x14d00470
abbrev Mh:=0x21040905
abbrev Mi:=[(IS,9),(Mc,9),(Md,9)]
abbrev Mj:=0x2eb80bae
abbrev Mk:=B 3575
abbrev Ml:=0x2ebaebae
abbrev Mm:=0x6baa222
abbrev Mn:=0x2800498c
abbrev Mo:=0x1e01e79e
abbrev Mp:=0x2a02aaaa
abbrev Mq:=B 3581
abbrev Mr:=0x3a000eba
abbrev Ms:=0x3a03ae80
abbrev Mt:=0x3a03aeba
abbrev Mu:=0x1202a632
abbrev Mv:=0x28010888
abbrev Mw:=[(Mp,9),(Mr,9),(Ms,9),(JZ,9)]
abbrev Mx:=[(Bf,7),(Cv,7),(zC,6),(Fz,6),(yX,6)]
abbrev My:=0x1e79e
abbrev Mz:=0x79e79e
abbrev MA:=0x78a612
abbrev MB:=0x7df7df
abbrev MC:=0x78b652
abbrev MD:=0x5418d
abbrev ME:=[(Cy,9),(Dq,8),(Cm,8),(Mz,8)]
abbrev MF:=0x1d74075d
abbrev MG:=0x7195933ce38d34a3c9388306101
abbrev MH:=0x1f0007df
abbrev MI:=0x16000652
abbrev MJ:=0x6c06db
abbrev MK:=0x58f34a4c9304483181
abbrev ML:=0xec0efb
abbrev MM:=0xe80672
abbrev MN:=[(DX,7),(MJ,7)]
abbrev MO:=0x1f7c07c0
abbrev MP:=0x1f7c07df
abbrev MQ:=0x16780652
abbrev MR:=[(Kx,9),(MF,8),(LZ,8),(MH,8),(MO,8),(Bf,7)]
abbrev MS:=0x1f7df01f
abbrev MT:=0x6da6997166d46936523cc2460c0
abbrev MU:=0x1d75d01d
abbrev MV:=0x1f7df7df
abbrev MW:=0x1678b652
abbrev MX:=0x905418d
abbrev MY:=0x3fffffffffffffffffffffffffffffffffffff
abbrev MZ:=[(MB,10),(MP,10),(MS,10),(Cy,9),(HL,9),(Mo,9),(Kx,9),(MU,9),(Cm,8),(La,8)]
abbrev M0:=0x27394a5294631
abbrev M1:=[(K5,10),(Bp,7),(Ld,7),(Hk,7)]
abbrev M2:=0x9ce70
abbrev M3:=[(Cm,10),(Cy,10)]
abbrev M4:=0x1b6db6c0
abbrev M5:=0x7046c3641600
abbrev M6:=0x175c05d7
abbrev Na:=0x16580452
abbrev Nb:=0x1040185
abbrev Nc:=0x1b6c06db
abbrev Nd:=0x12680652
abbrev Nf:=0x70071c7
abbrev Ng:=0xe00e38e
abbrev Nh:=0xf00f3cf
abbrev Ni:=0x600b242
abbrev Nj:=0x900418d
abbrev Nk:=[(Nf,8),(Ng,8)]
abbrev Nl:=B 4092
abbrev Nm:=B 4089
abbrev Nn:=[(Kx,10),(K5,10),(Cm,10),(M4,10),(Cy,10),(HL,10),(Mo,10),(Dq,9),(M6,9),(Nc,9),(MF,9),(LZ,9),(Nh,9)]
abbrev No:=0x10842108421084210
abbrev Np:=0x139ce739ca5294a52
abbrev Nq:=0x1f01f7df
abbrev Nr:=0x1600b652
abbrev Ns:=0x901418d
abbrev Nt:=[(MB,11),(Nq,11)]
abbrev Nu:=[(Cy,10),(Dq,10)]
abbrev Nv:=0x1e01e780
abbrev Nw:=0x6da6997166d46936523cc246
abbrev Nx:=0x1e79e780
abbrev Ny:=0x1678a600
abbrev Nz:=0x8014180
abbrev NA:=0x1e79e79e
abbrev NB:=0x1678a612
abbrev NC:=0x801418c
abbrev ND:=0x7ffffffffffffffffffffff
abbrev NE:=[(Mo,9),(Nx,8),(Mz,8),(LZ,8)]
abbrev NF:=0xd34d340
abbrev NH:=0xf00f3c0
abbrev NI:=0xb2cb2c0
abbrev NJ:=0xf3cf000
abbrev NK:=[(EA,7),(NF,7),(NH,7),(Di,7),(NI,7),(LH,7),(NJ,7)]
abbrev NL:=0x46318c631
abbrev NM:=0x1d75d740
abbrev NN:=[(MB,10),(NA,10),(MP,10),(NM,9),(Cy,9),(HL,9),(Mo,9),(Kx,9),(MU,9),(M4,8),(Mz,8)]
abbrev NO:=0x4e7294a5294631
abbrev NP:=0x8e28a189f8d68948537d259144e58d3cc48b30a2c84872464c53441c31424c10c0
abbrev NQ:=B 3582
abbrev NR:=B 2045
abbrev NS:=0x1c71c700
abbrev NT:=[(Nv,9),(NS,8)]
abbrev NU:=0x6d258f70c34a4c96467046c3641600
abbrev NV:=0xd75035d75
abbrev NW:=0xd61014905
abbrev NX:=[(Iq,11),(NV,11)]
abbrev NY:=0x59334a388407306101
abbrev NZ:=[(Iy,11),(Iq,11)]
abbrev Oa:=[(Iy,11),(JQ,11)]
abbrev Ob:=0x37037df7
abbrev Oc:=0x16023472
abbrev Od:=0x21014985
abbrev Oe:=0x17017017
abbrev Of:=0x37037037
abbrev Og:=0x16023032
abbrev Oh:=0x21014005
abbrev Oi:=[(Gy,8),(Oe,7),(Jy,7)]
abbrev Oj:=0x36000db6
abbrev Ok:=0x75c71a75571469364f50d38b50a3493873454c41031c2341
abbrev Ol:=[(C5,10),(Ic,9),(HL,9),(Of,9),(BS,7),(Oj,7)]
abbrev Om:=0x2738c630
abbrev On:=[(JA,10),(HL,10)]
abbrev Oo:=0x36036d80
abbrev Op:=[(Ic,9),(HL,9),(Gy,8),(Bt,8),(BS,7),(Oo,7),(Jy,7),(HZ,7),(yZ,7)]
abbrev Oq:=0x139ce7394a31
abbrev Os:=0xdf7037dc0
abbrev Ot:=0x96023440
abbrev Ou:=0xd61014980
abbrev Ov:=[(Bt,8),(HA,8),(Ja,8),(HN,7)]
abbrev Ow:=0x5c05c05d7
abbrev Ox:=0x89d81b7da7985d655451375251168c50a3c83876865455443c30c23c16c0
abbrev Oy:=[(Cy,9),(HF,8),(Ow,8),(Hv,8)]
abbrev Oz:=0x6d82460c0
abbrev OA:=0xc40031c71
abbrev OB:=0xd34034d34
abbrev OC:=0x15015555
abbrev OD:=0x71a71469361240d34a388287306101
abbrev OE:=[(Gy,8),(Bt,8),(Kh,8),(Jk,8),(OB,8),(OC,7),(Al,7),(FP,7)]
abbrev OF:=0x94a518c631
abbrev OG:=0x8c00008e3
abbrev OH:=0xd40d40d75
abbrev OI:=0x89f7d67d45d158e50d48c30a7882874448c21012c0
abbrev OJ:=0xd40d75035
abbrev OK:=0x940965940
abbrev OL:=0x34d34
abbrev OM:=0xd40d75d75
abbrev ON:=0xd40054905
abbrev OO:=[(CE,9),(OH,8),(OJ,8),(OA,7),(IU,7),(OK,7),(JF,6),(OL,5)]
abbrev OP:=0xa4e5294630
abbrev OQ:=0xdc0037df7
abbrev OR:=58254
abbrev OT:=0x37000df7
abbrev OU:=[(IN,8),(Hq,8),(JM,8),(IC,8),(Kh,8),(OT,8),(I9,8),(Ja,8)]
abbrev OV:=0x8c6318c631
abbrev OW:=0xdb6036036
abbrev OX:=0xcb2032c80
abbrev OY:=0x32032cb2
abbrev OZ:=[(OW,8),(IC,8),(OB,8),(Oo,7),(OX,7),(JX,7),(OY,7)]
abbrev Pa:=0x4a5294631
abbrev Pb:=0xcf3033033
abbrev Pc:=[(Ob,11),(Os,10),(Iy,10),(NV,10),(OQ,10),(Jb,10),(II,10),(Jg,9),(Gy,8),(JM,8),(Pb,8)]
abbrev Pd:=0x4e73946318c630
abbrev Pe:=0x3e03efbe
abbrev Pf:=0x3efbefbe
abbrev Pg:=0x16faa632
abbrev Ph:=0x2801498c
abbrev Pi:=0xffffffffffffffffffffffffffffffffffff
abbrev Pj:=0x2e02ebae
abbrev Pk:=[(NA,11),(Ml,11)]
abbrev Pl:=0x3aebaeba
abbrev Pm:=0x12eaa632
abbrev Pn:=0xfffffffffffffffffffff
abbrev Po:=[(NA,11),(Pl,11)]
abbrev Pp:=[(Mo,10),(LH,7),(Dk,6),(AZ,6),(Gk,6)]
abbrev Pq:=0x14a5270
abbrev Pr:=0x6b80222
abbrev Ps:=0x2800098c
abbrev Pt:=[(Pj,10),(Mj,10)]
abbrev Pu:=0x3aebae80
abbrev Pv:=0x75a5955d46916d070f44e64d2892c8
abbrev Pw:=[(Mt,10),(Pu,10)]
abbrev Px:=0x2aa80aaa
abbrev Py:=0x32cb2c80
abbrev Pz:=[(Mt,9),(GX,8),(Px,7),(Py,7)]
abbrev PA:=0x94a30
abbrev PB:=0x36db6d80
abbrev PC:=[(Pe,11),(NA,10),(Pl,10),(EJ,9),(EO,9),(Mj,8),(Lz,8),(PB,8),(Mz,8),(LZ,8)]
abbrev PD:=0x2739ce7294630
abbrev PE:=0xfbefbefbe
abbrev PF:=0x96faa632
abbrev PG:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev PH:=[(In,12),(Pf,12)]
abbrev PI:=0x9c09e79c0
abbrev PJ:=0x9c09e79e7
abbrev PK:=0x809a3062
abbrev PL:=0x940044985
abbrev PM:=[(PI,10),(BD,10)]
abbrev PN:=0xbc0befbef
abbrev PO:=0x80bab262
abbrev PP:=0xb4004498d
abbrev PQ:=0x6c06db6db
abbrev PS:=0x85f89d85c7db7985d659344d40b44a3c9407306144101
abbrev PT:=0x7c07df7df
abbrev PU:=0x8078b652
abbrev PV:=0x74005418d
abbrev PW:=0xa80a80aaa
abbrev PX:=0x69a01a
abbrev PY:=0xe38038
abbrev PZ:=0xe80ebaeba
abbrev Qa:=0x80eaa632
abbrev Qb:=[(J0,10),(PW,8),(Gk,6),(PX,6),(PY,6)]
abbrev Qc:=0x14a5250
abbrev Qd:=0xf80fbefbe
abbrev Qe:=0x80faa632
abbrev Qf:=0xf0001498c
abbrev Qg:=0xec0efbefb
abbrev Qh:=0x80eab672
abbrev Qi:=0xe40050889
abbrev Qj:=[(PZ,11),(Jg,10)]
abbrev Qk:=0x8df7de7978d479188e58d30a7c84877845c24412c0
abbrev Ql:=0xec0efbec0
abbrev Qm:=0x80eab640
abbrev Qn:=0xe40050880
abbrev Qo:=0x6db6c06c0
abbrev Qp:=0x9e79e7
abbrev Qq:=0x9a3062
abbrev Qr:=0x44985
abbrev Qs:=0x5d75c05c0
abbrev Qt:=0x3c03c03c0
abbrev Qu:=0x81f7de81555484e80d7cc309248487782541240
abbrev Qv:=0x74075d740
abbrev Qw:=0x709640
abbrev Qx:=0x740054100
abbrev Qy:=[(GP,7),(IU,7)]
abbrev Qz:=0x75d740740
abbrev QA:=0x1b6c06c0
abbrev QB:=0x1d740740
abbrev QC:=0x7df7c07c0
abbrev QD:=B 3903
abbrev QE:=0x96780640
abbrev QF:=0x749040180
abbrev QG:=[(Qs,9),(Qt,8),(JL,7),(Qz,8),(QA,7),(QB,7)]
abbrev QH:=0x27394e51
abbrev QI:=0xec0ec0efb
abbrev QJ:=0x8e07196d865765460b6086857046c3641600
abbrev QK:=[(Ql,11),(QI,11)]
abbrev QL:=0x38e38e00
abbrev QM:=0x6d675371259054f6cd5cc48b4ca5495874464032c1280
abbrev QN:=0x39e79e40
abbrev QO:=0x10e29640
abbrev QP:=0x29050800
abbrev QQ:=[(Ba,9),(QL,8),(Gv,7)]
abbrev QR:=0x19659640
abbrev QS:=[(ER,10),(QN,10),(Ct,10),(GJ,9),(FC,9),(QR,8),(Gf,8),(Ga,8)]
abbrev QT:=0x9ce7294631
abbrev QU:=0xdf7df7
abbrev QV:=0xda3472
abbrev QW:=0x54985
abbrev QX:=0xcc0cf3cf3
abbrev QY:=[(PQ,11),(QX,11)]
abbrev QZ:=0xe80e80eba
abbrev Q8:=0xe80ebae80
abbrev Q9:=0x68069a69a
abbrev Ra:=[(J0,9),(QZ,8),(Q8,8),(Q9,8)]
abbrev Rb:=0xac0ac0aeb
abbrev Rc:=0x38038e00
abbrev Rd:=[(QL,7),(Gv,6),(Rc,6),(CY,6)]
abbrev Re:=0x6c06db6c0
abbrev Rf:=0x85f89d85c7db7985d659344d40b44a3c9407306
abbrev Rg:=0x6c06db01b
abbrev Rh:=[(FV,10),(PZ,10),(Ct,9),(Rb,9),(Re,9),(Rg,8)]
abbrev Ri:=0x27294a31
abbrev Rj:=0xefbefb
abbrev Rk:=0xeab672
abbrev Rl:=0x50889
abbrev Rm:=0xec003befb
abbrev Rn:=0x8002b672
abbrev Ro:=0xe40010889
abbrev Rp:=[(Rj,11),(Rm,11)]
abbrev Rq:=0xac0aebaeb
abbrev Rr:=0xe40e79039
abbrev Rs:=[(Rq,10),(Jg,9),(FV,9),(J0,9),(Rb,9),(Re,9),(Ct,8),(Rg,8),(Rr,8)]
abbrev Rt:=0x139ce5294a51
abbrev Ru:=0xb8002ebae
abbrev Rv:=0xb80baebae
abbrev Rw:=0x80baa222
abbrev Rx:=0xb0000498c
abbrev Ry:=[(Rq,10),(PJ,9),(Rv,9),(Dq,8)]
abbrev Rz:=0x3cf3c03c0
abbrev RA:=0x8438027c1780
abbrev RB:=0x79e780780
abbrev RC:=0x5c05c05c0
abbrev RD:=[(Rz,9),(Qo,8),(RB,8),(Qz,8),(MO,8),(RC,7)]
abbrev RE:=0xf40f40f7d
abbrev RF:=0xf00670
abbrev RG:=0xf4004090d
abbrev RH:=0x9e79e7000
abbrev RI:=0x9e79e7027
abbrev RJ:=0x869a3022
abbrev RK:=0x961044005
abbrev RL:=0xf80f80fbe
abbrev RM:=0xbc0bef
abbrev RN:=0xb80262
abbrev RO:=0x4098d
abbrev RP:=0xfc0fff
abbrev RQ:=0xf80672
abbrev RR:=0x1fffffffffffffffffff
abbrev RS:=0xfc0fc0fff
abbrev RT:=0x80f80672
abbrev RU:=0xf4004098d
abbrev RV:=[(QI,10),(Rb,9),(RE,9),(RL,9),(RP,9)]
abbrev RW:=0x118c630
abbrev RX:=0x8d77d48d188e58d30a7884878c45c24412c0
abbrev RY:=0xf8003efbe
abbrev RZ:=0xfc0ffffff
abbrev R0:=0x80fab672
abbrev R1:=0xf4005498d
abbrev R2:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev R3:=[(Qg,12),(PN,11),(RS,11),(Iu,10),(J4,10),(OM,10),(OQ,10),(RY,10),(CE,9),(Rb,9)]
abbrev R4:=0x27394a5294630
abbrev R5:=0x555015540
abbrev R6:=0x89c89b79a7188157947126d060e68c54a409488506383302280
abbrev R7:=0x34d340340
abbrev R8:=0x843802780
abbrev R9:=0x659659000
abbrev Sa:=0x75d75d740
abbrev Sb:=0x14709640
abbrev Sc:=0x749054100
abbrev Sd:=[(NM,10),(IU,8),(R5,8),(R7,7),(R9,7)]
abbrev Se:=0x139ca50
abbrev Sf:=0x34d34d000
abbrev Sg:=0x965965000
abbrev Sh:=0x8e081e8dd8db81781579174e5cc7897485c6443382300
abbrev Si:=0x2c02c02c
abbrev Sj:=0xb6db6d02d
abbrev Sk:=0xb6904400d
abbrev Sl:=[(Hm,10),(Sf,8),(Sg,8),(Si,7)]
abbrev Sm:=0x9ca50
abbrev Sn:=0x9e79e79c0
abbrev So:=0x869a3040
abbrev Sq:=0x961044980
abbrev Sr:=[(DL,10),(HP,9),(Sg,8),(BB,6)]
abbrev Ss:=0xa4a30
abbrev St:=0xb2c000b2c
abbrev Su:=87381
abbrev Sv:=0x540015555
abbrev Sw:=0x540014105
abbrev Sx:=0x965940025
abbrev Sy:=0xb6db40b6d
abbrev Sz:=0xb6904090d
abbrev SA:=[(Ax,10),(R7,8),(St,7),(Sx,7)]
abbrev SB:=0x9ce50
abbrev SC:=0x2d02db6d
abbrev SD:=0x4029260
abbrev SE:=0x2900490d
abbrev SF:=0x3cf3cf000
abbrev SG:=0x2cb2cb00
abbrev SH:=B 3823
abbrev SI:=[(Bp,7),(Bz,7)]
abbrev SJ:=0x2d02db40
abbrev SK:=0x4b29240
abbrev SM:=0x29044900
abbrev SN:=[(SG,9),(AR,9),(SJ,9),(KE,9)]
abbrev SP:=0xb6db6db40
abbrev SQ:=0xb69044900
abbrev SR:=0x170175c0
abbrev SS:=0x16016596
abbrev SV:=0x16003452
abbrev SW:=0x1014185
abbrev SX:=[(SR,9),(Nf,9),(OC,9),(SS,8)]
abbrev SY:=B 3837
abbrev SZ:=B 3835
abbrev S0:=[(Hk,9),(Hg,9),(Hi,9),(BK,7),(Si,7)]
abbrev S1:=0x139c631
abbrev S2:=0x3c03cf00
abbrev S3:=0x75c75b6da7186d775451269175050f74e44c74b44a5c92c8246
abbrev S4:=[(S2,9),(Fx,9),(CO,9),(Lq,9)]
abbrev S5:=B 3935
abbrev S6:=0x5d70005c0
abbrev S7:=0x79e000780
abbrev S8:=[(Qo,10),(Qt,9),(S6,9),(S7,9)]
abbrev S9:=B 3951
abbrev Ta:=0x4d30134c0
abbrev Tb:=0x89e89c7997188967d479371264e58d30a608487
abbrev Tc:=0x4d30004c0
abbrev Td:=0x596000580
abbrev Te:=0x96003440
abbrev Tf:=0x541014180
abbrev Tg:=[(SR,9),(Ta,9),(DJ,7),(Tc,7),(Td,6)]
abbrev Th:=0x149ce31
abbrev Ti:=0xfbe03ef80
abbrev Tj:=0x31c71000
abbrev Tk:=[(Gp,9),(Ba,9),(QL,8),(G0,8),(Gv,7),(Tj,7)]
abbrev Tl:=0x27394a31
abbrev Tm:=B 3963
abbrev Tn:=[(Ow,10),(Hv,10),(HF,10),(Cy,10),(BZ,8)]
abbrev To:=0x138c631
abbrev Tp:=B 3999
abbrev Tq:=0x238c08c0
abbrev Tr:=0x75965875775464b6486025c12c0
abbrev Ts:=[(Ap,9),(BS,9),(Bz,7),(Tq,7),(CV,7)]
abbrev Tt:=0x139ce31
abbrev Tu:=0xcf3cc0cc0
abbrev Tv:=0x8e28de79d7dc8db89a6d85d67d579471375271164f58e4cc38b50a3876862c52831c2180
abbrev Tw:=0xdf7dc0dc0
abbrev Tx:=0x96d80440
abbrev Ty:=0xd61040980
abbrev Tz:=B 4027
abbrev TA:=0xd75d75035
abbrev TB:=0x14d21030
abbrev TC:=0xd61054005
abbrev TD:=0xd75d40d40
abbrev TE:=0xd75d40d75
abbrev TF:=0xd61040905
abbrev TG:=[(Ap,9),(OH,9),(TD,9),(Kh,9)]
abbrev TH:=0xf7df40f7d
abbrev TI:=0x14f00670
abbrev TJ:=0xf6904090d
abbrev TK:=[(Hm,9),(JF,7),(C1,7),(EP,7),(G1,6)]
abbrev TL:=0x149ce71
abbrev TM:=0x3ffff03f
abbrev TN:=0x16fab032
abbrev TO:=0x7fffffffffffffffffffffffffffffffff
abbrev TP:=0x2fbefbc0
abbrev TQ:=0x6bab240
abbrev TR:=0x29044980
abbrev TS:=0x1f7df7c0
abbrev TT:=0x1678b640
abbrev TU:=0x9054180
abbrev TV:=0x35d75000
abbrev TW:=0x75a7187575d675571471361169058e50c68b609587506445403381300
abbrev TX:=[(Ba,9),(TV,8),(Bt,8)]
abbrev TY:=0x3df7df40
abbrev TZ:=0x14f29640
abbrev T0:=0x29054900
abbrev T1:=0x269a6000
abbrev T2:=[(DJ,7),(BN,7),(T1,6),(Tq,6)]
abbrev T3:=[(Bk,10),(ED,10)]
abbrev T4:=[(Bk,10),(QN,10)]
abbrev T5:=0x1d75d000
abbrev T6:=[(NM,9),(ED,9),(EO,9),(QN,9),(AR,8),(Bt,8),(S2,8),(AM,7),(Md,7),(T5,7),(TV,7),(GP,7),(QB,7)]
abbrev T7:=0x139ce739ca528c631
abbrev T8:=[(CK,7),(Ap,7),(KE,7),(zJ,7),(Au,7)]
abbrev T9:=0x39e40e79
abbrev Ua:=[(TY,11),(CP,10),(CE,9),(MU,9),(Ax,9),(Gy,8),(EF,8),(ER,8),(T9,8)]
abbrev Ub:=0x139ce7294a30
abbrev Uc:=0xf40f7df7d
abbrev Ud:=0xf4005490d
abbrev Ue:=[(CP,10),(OM,10)]
abbrev Uf:=[(DQ,9),(EJ,9)]
abbrev Ug:=0xd34000034
abbrev Uh:=[(DQ,9),(OJ,8),(Sg,7),(Ji,7),(IH,7),(C1,6),(Ug,5)]
abbrev Ui:=0x527294a30
abbrev Uj:=0xf7df7d03d
abbrev Uk:=0xf6905400d
abbrev Ul:=[(GE,10),(TA,10)]
abbrev Um:=0x1d01d740
abbrev Un:=0x75d01d740
abbrev Uo:=0x14009640
abbrev Up:=0x749014100
abbrev Uq:=[(Um,7),(R5,7)]
abbrev Ur:=0x75d75d000
abbrev Us:=[(NF,7),(zJ,7)]
abbrev Ut:=0x34d34d340
abbrev Uu:=0x555555540
abbrev Uv:=0x659659640
abbrev Uw:=0x71c71c700
abbrev Ux:=[(NM,9),(Qv,8),(Qz,8),(Un,8),(Ur,8),(Ut,8),(Uu,8),(Uv,8),(Uw,8)]
abbrev Uy:=0x118c6318c630
abbrev Uz:=0xe38038e00
abbrev UA:=0xe79e79e40
abbrev UB:=0xe69050800
abbrev UC:=[(QN,9),(y5,7),(R9,7),(Uz,7)]
abbrev UD:=0x94a50
abbrev UE:=0xf3c03cf3c
abbrev UF:=0x2c02cb00
abbrev UG:=0xa40a40a40
abbrev UH:=[(ED,9),(R7,7),(OK,7),(Sg,7),(UF,6),(UG,5)]
abbrev UJ:=0x29394a50
abbrev UK:=0x71b6d96d86575955535526cb54a289508247246685504103201200
abbrev UL:=0x555000540
abbrev UM:=0xc40c40c40
abbrev UN:=[(OH,8),(Kh,8),(Md,7),(Bz,6),(CV,6),(DT,5),(UL,5),(UM,5),(Ug,5)]
abbrev UO:=0x14a52939ca31
abbrev UP:=[(AR,8),(Bt,8)]
abbrev UQ:=0xf7df7df7d
abbrev UR:=0xf6905490d
abbrev US:=[(EV,12),(Uc,11),(Uj,11),(Sa,10),(UA,10),(NV,10),(UE,10),(OM,10),(SP,10),(TE,10),(Bk,9),(EO,9),(MU,9),(Ax,9)]
abbrev UT:=0x210842108421084210
abbrev UU:=0x2739ce5294a5294630
abbrev UV:=0xb6d02d
abbrev UW:=0xd34d000
abbrev UX:=0x6da6956d34cf48e68d50c6085473c6
abbrev UY:=[(EH,7),(UW,6)]
abbrev UZ:=0xcc0000cf3
abbrev U0:=[(Hq,9),(IC,9),(JM,9),(Kh,9),(IN,9),(BS,7),(Oj,7),(UZ,7)]
abbrev U1:=0x9ce718c631
abbrev U2:=0x580580596
abbrev U3:=0xcb2c80c80
abbrev U4:=0x596000596
abbrev U5:=0xdb6d80db6
abbrev U6:=0x96d80432
abbrev U7:=[(U2,8),(U3,8)]
abbrev U8:=[(IC,8),(Oj,6),(U4,6),(IA,6)]
abbrev U9:=0x9ce71
abbrev Va:=0xdf7dc0df7
abbrev Vb:=B 4062
abbrev Vc:=0x96d80472
abbrev Vd:=0xd61040985
abbrev Ve:=B 4061
abbrev Vf:=[(Jb,10),(TE,10),(U5,10),(Ow,9),(Tu,9),(BD,8),(BH,8)]
abbrev Vg:=0x4e7294631
abbrev Vh:=[(HA,9),(Hq,9),(Jg,9),(Ta,8),(HS,7),(JX,7),(OA,7),(Ji,7)]
abbrev Vi:=0x9ce7394631
abbrev Vj:=0xcf3cf3cc0
abbrev Vk:=0x5c55844c1480
abbrev Vl:=0xeba03aeba
abbrev Vm:=0x29a69
abbrev Vn:=0x29029a69
abbrev Vo:=B 4078
abbrev Vp:=0x29260
abbrev Vq:=0x29000809
abbrev Vr:=[(QN,9),(GJ,8),(FC,8),(Au,7),(Gv,6)]
abbrev Vs:=0x149ca51
abbrev Vt:=0x37df7000
abbrev Vu:=0xdf7037
abbrev Vv:=0xda3032
abbrev Vw:=0x54005
abbrev Vx:=0x37df7037
abbrev Vy:=0x16da3032
abbrev Vz:=0x21054005
abbrev VA:=[(DQ,9),(Of,9),(Lw,8),(Vt,8),(Vu,8),(Cv,7)]
abbrev VB:=0x2518c610
abbrev VC:=0xdc0df7037
abbrev VD:=0xdf7df7037
abbrev VE:=0x96da3032
abbrev VF:=[(Vx,10),(TA,10),(Of,9),(RI,9),(VC,9)]
abbrev VG:=0x118c610
abbrev VH:=0xffffff03f
abbrev VI:=0x96fab032
abbrev VJ:=[(VD,11),(Uj,11)]
abbrev VK:=[(DL,9),(BH,8),(RH,8),(HN,7)]
abbrev VL:=0x85e6da6997166d46936523cc246
abbrev VM:=0x26980026
abbrev VN:=[(Kx,9),(KC,9),(Ax,9),(BS,7),(KI,7),(Ku,7),(DX,7),(Lf,7),(LK,7),(zT,6),(Aq,6),(VM,6)]
abbrev VO:=0x842108421084210
abbrev VP:=0xa52939ce739c631
abbrev VQ:=0x15015540
abbrev VR:=[(Ba,8),(VQ,7),(BN,7),(Md,7),(TV,7)]
abbrev VS:=0x1294a51
abbrev VT:=0x965025965
abbrev VU:=0x961004905
abbrev VV:=0x1c71c01c
abbrev VW:=0x71c71c
abbrev VX:=0xd34d34
abbrev VY:=0x3cf3cf3c
abbrev VZ:=0x14f28630
abbrev V0:=[(EO,9),(Ar,8),(VV,8),(EH,8),(VW,8),(VX,8),(GX,8)]
abbrev V1:=0x4a5294a51
abbrev V2:=0x2db4002d
abbrev V3:=0x4b00020
abbrev V4:=0x2904000d
abbrev V5:=[(Hm,9),(DQ,9),(MU,9),(ER,9),(VV,8),(EH,8),(UV,7),(V2,7)]
abbrev V6:=0x9ce528c631
abbrev V7:=0x75d75d
abbrev V8:=0x29a40a40
abbrev V9:=0xa40a69
abbrev Wa:=[(Ar,8),(Ap,8),(Do,6),(V8,6),(DS,6),(V9,6),(zH,6)]
abbrev Wb:=0x4e739ce31
abbrev Wc:=0xf3cf3c
abbrev Wd:=B 4086
abbrev We:=B 4085
abbrev Wf:=[(VY,11),(GE,11),(V7,10),(DB,10),(ED,10),(Ax,10),(AM,9),(Wc,9),(Hm,9),(Mf,9),(NM,9),(DQ,9),(EO,9),(Ct,9)]
abbrev Wg:=0x2739ce739ce5294a31
abbrev Wh:=0x3fffffc0
abbrev Wi:=0x16fab640
abbrev Wj:=0x29054980
abbrev Wk:=0x71959334a3c9388407306
abbrev Wl:=0x37df7dc0
abbrev Wm:=0x16da3440
abbrev Wn:=0x21054980
abbrev Wo:=[(K5,10),(M4,10)]
abbrev Wp:=[(K5,10),(ED,10)]
abbrev Wq:=[(TS,11),(TP,11)]
abbrev Wr:=0x33cf3cc0
abbrev Ws:=[(Wr,10),(Bk,10)]
abbrev Wt:=[(TS,11),(Wl,11)]
abbrev Wu:=[(Bk,10),(AI,9)]
abbrev Wv:=[(TY,11),(K5,9),(Wr,9),(S2,8),(Pu,8),(MO,8)]
abbrev Ww:=0x2739ca50
abbrev Wx:=0x3cf00f
abbrev Wy:=[(Dq,10),(La,9),(K5,9),(Kx,9)]
abbrev Wz:=0x2e02eb80
abbrev WA:=[(DL,10),(DD,8),(UW,7),(Wz,7),(NH,7)]
abbrev WB:=0x139ce50
abbrev WC:=[(Lm,11),(AE,11)]
abbrev WD:=[(Kx,9),(KC,9),(Ax,9),(AR,8),(Hm,8),(Pj,8),(LO,8),(L2,8)]
abbrev WE:=0x9ce739ca52
abbrev WF:=[(Gy,8),(Bt,8)]
abbrev WG:=0xf6905498d
abbrev WH:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev WI:=[(MV,12),(Ka,10),(J0,10),(Fx,9),(EF,9)]
abbrev WJ:=0x15ad292
abbrev WK:=[(Dd,10),(J0,10),(Nx,10),(Nv,9),(KI,9),(Cm,9),(Kx,9),(M4,9),(MU,9)]
abbrev WL:=0x15ad6b5ad294
abbrev WM:=B 3807
abbrev WN:=[(PE,13),(RZ,13),(Sa,11),(Sj,11),(Sn,11),(Sy,11),(SC,10),(C5,10),(SF,9)]
abbrev WO:=0x15a52739ce31
abbrev WP:=[(TH,12),(TM,12),(TP,11),(Ob,11),(J4,11),(Jb,11),(TS,11)]
abbrev WQ:=0x4e739ce52
abbrev WR:=[(UQ,13),(Va,12),(Vj,11),(Vl,11),(PQ,11),(VH,12),(Rq,10),(QI,10),(Sn,10),(UA,10),(Rz,9),(Hv,9),(J9,9)]
abbrev WS:=0x15ad694a52539ce51
abbrev WT:=[(KK,11),(Mo,10),(DL,10),(DQ,10),(Bk,10),(J9,10),(VT,10)]
abbrev WU:=0x5294a5293
abbrev WV:=[(MV,12),(KK,11),(C5,10),(Dd,10),(Jg,10),(J0,10),(Rq,10),(CE,9),(Kx,9),(HL,9),(MU,9),(KC,9),(Ax,9),(EJ,9),(Of,9)]
abbrev WW:=0x4210842108421084210
abbrev WX:=0x56b5ad6b5ad294a5272
abbrev WY:=[(RZ,13),(MV,12),(Wh,12),(Qg,12),(KP,12),(Ob,11),(TY,11),(Pe,11),(Rq,10),(Cy,9),(CE,9),(Kx,9),(MU,9),(NM,9),(Mo,9),(KC,9),(Ax,9),(ED,9),(Ic,9),(Wr,9),(C5,9)]
abbrev WZ:=0x108421084210842108421084210
abbrev Xa:=0x15ad6b5ad6b5ad6b49ce7294a51
lemma Xb:(((((((j2 yX 13394 65665 yY)&&(j2 yZ 13394 82309 y4))&&(j2 zC zE zF zG))&&(j2 zJ zK zL zM))&&((((j2 zO zP zQ zR)&&(j2 zT zV zW yY))&&(j2 zX zY zZ Ai))&&(j2 Al An Ao zM)))&&((((j2 Ar As At y4)&&(j2 Ax Ay Az AA))&&(j2 AE AF AG AH))&&(j2 AI AK AL zM)))&&((((j2 AR AT AU y4)&&(j2 AW AX AY zG))&&(j2 Bb 45634 137 yY))&&(j2 Bf Bg Bh zM)))=true:=by decide +kernel
lemma Xc:(((((((j2 Bk Bl Bm AA)&&(j2 Bp Bq Bh zG))&&(j2 Bv Bw Bx y4))&&(j2 BD BE BF AA))&&((((j2 BW BX BY zM)&&(j2 B7 B8 B9 zR))&&(j2 Cf Cg Ch Ci))&&(j2 Cm Cn Co Cp)))&&((((j2 Cx 12354 16773 zG)&&(j2 Cy Cz CA AA))&&(j2 CG CI CJ y4))&&(j2 CP CQ CR CS)))&&((((j2 C5 C6 C7 C8)&&(j2 De Df Dh Ai))&&(j2 Dm Dn 16780 zM))&&(j2 Dq Dr Ds AA)))=true:=by decide +kernel
lemma Xd:(((((((j2 DF DG DH zM)&&(j2 DL DM DN AA))&&(j2 DX DY DZ zM))&&(j2 EJ EK EL EM))&&((((j2 ER ES ET AA)&&(j2 EV EW EX EY))&&(j2 Dd FH FI C8))&&(j2 FN 46674 65673 Ai)))&&((((j2 CE FR FT AA)&&(j2 FY F0 F1 y4))&&(j2 Gl Gm 65672 Gn))&&(j2 Ct zP Gr Cp)))&&((((j2 GE GF GG zR)&&(j2 GM GN GO AA))&&(j2 GS GT AL GU))&&(j2 G2 Hb Hc CS)))=true:=by decide +kernel
lemma Xe:(((((((j2 Hm Hn Ho C8)&&(j2 Hv Hw Hx C8))&&(j2 HF HG HH AA))&&(j2 HP HQ HR AA))&&((((j2 HU HV HW AA)&&(j2 Ic Id Ie EM))&&(j2 Ih Ii Ij Ik))&&(j2 Iq Ir Is zR)))&&((((j2 Iu Iv Iw AH)&&(j2 IC ID IE C8))&&(j2 II IJ IK AH))&&(j2 IW IX IY IZ)))&&((((j2 Jb Jc Jd zR)&&(j2 Jk Jl Jm Jn))&&(j2 Jp Jq Jr EM))&&(j2 JA JB JC C8)))=true:=by decide +kernel
lemma Xf:(((((((j2 JH JI JJ Ai)&&(j2 JM JN JO EM))&&(j2 JQ JR JS zR))&&(j2 J0 J1 J2 AA))&&((((j2 J4 J5 J6 AH)&&(j2 Kf zV Kg Gn))&&(j2 Kh Ki Kj EM))&&(j2 In Ko Kp Ik)))&&((((j2 Kx Ky Kz C8)&&(j2 KK KL KM AH))&&(j2 KP KQ KR EY))&&(j2 KS KT KU C8)))&&((((j2 KX KY KZ zR)&&(j2 K5 K6 K7 EM))&&(j2 La Lb Lc AA))&&(j2 Lf Lg Lh zM)))=true:=by decide +kernel
lemma Xg:(((((((j2 Lj Lk Ll Jn)&&(j2 Lm Ln Lo zR))&&(j2 Lr Ls Lu Jn))&&(j2 Lw Lx Ly EM))&&((((j2 LL LM LN AA)&&(j2 LO LP DZ Cp))&&(j2 LQ LR LS Jn))&&(j2 LT LU LV CS)))&&((((j2 LZ L0 L1 Cp)&&(j2 Mf Mg Mh AA))&&(j2 Ml Mm Mn CS))&&(j2 Mt Mu Mv EM)))&&((((j2 Mz MA 82316 EM)&&(j2 MB MC MD CS))&&(j2 MH MI Lh Jn))&&(j2 ML MM DZ GU)))=true:=by decide +kernel
lemma Xh:(((((((j2 MP MQ Kz CS)&&(j2 MV MW MX MY))&&(j2 M6 Na Nb EM))&&(j2 Nc Nd F1 EM))&&((((j2 Nh Ni Nj C8)&&(j2 Nq Nr Ns zR))&&(j2 Nx Ny Nz Cp))&&(j2 NA NB NC ND)))&&((((j2 NV C6 NW CS)&&(j2 Ob Oc Od zR))&&(j2 Of Og Oh IZ))&&(j2 Os Ot Ou zR)))&&((((j2 OM FR ON zR)&&(j2 Pf Pg Ph Pi))&&(j2 Pl Pm Mv Pn))&&(j2 Mj Pr Ps AA)))=true:=by decide +kernel
lemma Xi:(((((((j2 PE PF Kp PG)&&(j2 PJ PK PL AH))&&(j2 PN PO PP Ik))&&(j2 PT PU PV Ik))&&((((j2 PZ Qa J2 ND)&&(j2 Qd Qe Qf EY))&&(j2 Qg Qh Qi MY))&&(j2 Ql Qm Qn CS)))&&((((j2 Qp Qq Qr AA)&&(j2 Qv Qw Qx C8))&&(j2 QC QE QF zR))&&(j2 QN QO QP EM)))&&((((j2 QU QV QW CS)&&(j2 Rj Rk Rl Pn))&&(j2 Rm Rn Ro zR))&&(j2 Rv Rw Rx zR)))=true:=by decide +kernel
lemma Xj:(((((((j2 RE RF RG zR)&&(j2 RI RJ RK zR))&&(j2 RM RN RO Jn))&&(j2 RP RQ RO RR))&&((((j2 RS RT RU Pi)&&(j2 RZ R0 R1 R2))&&(j2 Sa Sb Sc AH))&&(j2 Sj Hn Sk CS)))&&((((j2 Sn So Sq AH)&&(j2 Sv 5200 Sw Ai))&&(j2 Sy Ay Sz ND))&&(j2 SC SD SE AA)))&&((((j2 ED SK SM AA)&&(j2 SP SK SQ zR))&&(j2 HL SV SW AA))&&(j2 Hy Te Tf C8)))=true:=by decide +kernel
lemma Xk:(((((((j2 Tw Tx Ty AH)&&(j2 TA TB TC zR))&&(j2 TE Mg TF zR))&&(j2 TH TI TJ EY))&&((((j2 TM TN GG TO)&&(j2 TP TQ TR CS))&&(j2 TS TT TU ND))&&(j2 TY TZ T0 CS)))&&((((j2 Uc CQ Ud Ik)&&(j2 Uj GF Uk EY))&&(j2 Un Uo Up AA))&&(j2 UA QO UB AH)))&&((((j2 UQ EW UR R2)&&(j2 U5 U6 IE CS))&&(j2 Va Vc Vd Ik))&&(j2 Vn Vp Vq y4)))=true:=by decide +kernel
lemma Xl:(((((j2 Vu Vv Vw GU)&&(j2 Vx Vy Vz ND))&&(((j2 VD VE TC EY)&&(j2 VH VI Uk R2))&&(j2 VT An VU GU)))&&((j2 VY VZ FI CS)&&(j2 V2 V3 V4 zM)))&&(((j2 Wh Wi Wj TO)&&(j2 Wl Wm Wn CS))&&(j2 c9 g4 WG WH)))=true:=by decide +kernel
lemma Xm:(((((((a7 yX 0 0 5 dk)&&(a7 yZ 16 18 8 [(yX,6)]))&&(a7 zC 0 0 6 dk))&&(a7 zJ 16 16 7 [(zH,7)]))&&((((a7 zO 16912 20050 11 zS)&&(a7 zT 0 0 5 dk))&&(a7 zX 16 18 8 [(zT,6)]))&&(a7 Al 16 18 8 [(zT,6)])))&&((((a7 Ar 16 18 8 [(Aq,6)])&&(a7 Ax AC AD 10 AB))&&(a7 AE 16 16 11 [(Ax,11)]))&&(a7 AI 16 17 8 [(zC,7)])))&&((((a7 AR 16 17 8 [(AP,7)])&&(a7 AW 0 0 5 dk))&&(a7 AI 16 18 8 [(AZ,6)]))&&(a7 Bb 0 0 5 dk)))=true:=by decide +kernel
lemma Xn:(((((((a7 Bf 16 18 8 [(Bd,6)])&&(a7 Bk AC Bo 10 Bn))&&(a7 Bp 0 0 6 dk))&&(a7 Bf 16 17 8 [(Bp,7)]))&&((((a7 AR 16 17 8 [(Bs,7)])&&(a7 Bk AC Bo 10 Bu))&&(a7 Bv 16 16 7 [(Bp,7)]))&&(a7 BD 16912 19025 9 BG)))&&((((a7 Al 528 561 8 BP)&&(a7 Al 16912 18993 8 BR))&&(a7 BW 16 16 7 [(BK,7)]))&&(a7 B7 Cb Cc 11 Ca)))&&((((a7 Cf 0 0 5 dk)&&(a7 Cm Cr Cs 9 Cq))&&(a7 Bf 16 17 7 [(Cu,6)]))&&(a7 Cx 0 0 5 dk)))=true:=by decide +kernel
lemma Xo:(((((((a7 zC 0 0 5 dk)&&(a7 Bp 0 0 5 dk))&&(a7 Cy CC CD 9 CB))&&(a7 CG 16 17 8 [(zC,7)]))&&((((a7 yZ 16 18 8 [(Cx,6)])&&(a7 CP AC CU 11 CT))&&(a7 AR 16912 17969 7 CX))&&(a7 Bk 16912 20049 9 CZ)))&&((((a7 C5 Cr Db 9 Da)&&(a7 De 16 16 7 [(Cd,7)]))&&(a7 Dm 16 17 7 [(Dk,6)]))&&(a7 Dq Du DA 9 Dt)))&&((((a7 DF 16 16 6 [(zC,6)])&&(a7 DL CC DP 9 DO))&&(a7 Ax CC DW 9 DV))&&(a7 DX 16 16 6 [(Cd,6)])))=true:=by decide +kernel
lemma Xp:(((((((a7 DL 528 560 8 EC)&&(a7 Bf 16 16 6 [(Bp,6)]))&&(a7 EJ 528 560 8 EN))&&(a7 ER 16 17 8 [(EP,7)]))&&((((a7 EV E7 E8 12 EZ)&&(a7 Ar 16 18 8 [(DS,6)]))&&(a7 AI 16912 18993 8 FB))&&(a7 Dd AC FK 10 FJ)))&&((((a7 FN 16 18 8 [(FM,6)])&&(a7 CE AC Bo 10 FU))&&(a7 FY 528 561 8 F2))&&(a7 De 528 593 8 F5)))&&((((a7 DF 528 561 8 Gd)&&(a7 ER Cr Gi 10 Gh))&&(a7 Gl 16 18 8 [(Gk,6)]))&&(a7 Ct Du Gu 10 Gs)))=true:=by decide +kernel
lemma Xq:(((((((a7 zO 16 16 11 [(Ct,11)])&&(a7 DF 16 16 7 [(zC,7)]))&&(a7 ER AC AD 9 Gx))&&(a7 GE AC GI 11 GH))&&((((a7 GM 16 16 9 [(GJ,9)])&&(a7 Gl 16 16 6 [(Gk,6)]))&&(a7 GS AC GW 9 GV))&&(a7 G2 16 17 11 [(GM,10)])))&&((((a7 G2 He Hf 11 Hd)&&(a7 CG 16 16 7 [(Bp,7)]))&&(a7 Bf 16 16 7 [(Bp,7)]))&&(a7 Hm Cr Gi 9 Hp)))&&((((a7 AI 528 561 8 Hs)&&(a7 Hv 16 16 9 [(Ht,9)]))&&(a7 HF 528 560 9 HI))&&(a7 Cy AC HK 9 HJ)))=true:=by decide +kernel
lemma Xr:(((((((a7 C5 16912 20081 9 HM)&&(a7 HP 16 16 8 [(HN,8)]))&&(a7 HU 16 16 8 [(HS,8)]))&&(a7 Ic Cr Ig 8 If))&&((((a7 Ih E7 Im 12 Il)&&(a7 Ic 16 16 9 [(Ip,9)]))&&(a7 Iq 528 528 10 It))&&(a7 HF 16 16 9 [(HC,9)])))&&((((a7 Hv 16 16 9 [(AI,9)])&&(a7 Iu 528 528 10 Ix))&&(a7 IC 16 16 8 [(IA,8)]))&&(a7 zJ 16 16 6 [(zH,6)])))&&((((a7 II AC IM 10 IL)&&(a7 Hm 16 16 8 [(EH,8)]))&&(a7 Ar 16 17 7 [(IQ,6)]))&&(a7 IW 16 16 7 [(IU,7)])))=true:=by decide +kernel
lemma Xs:(((((((a7 Jb Du Jf 10 Je)&&(a7 Jk 528 560 9 Jo))&&(a7 Jp 16 16 8 [(Ji,8)]))&&(a7 Ih 16 17 12 [(Iq,11)]))&&((((a7 Ih 16 17 12 [(Iy,11)])&&(a7 Ih Jv Jw 12 Ju))&&(a7 JA 16912 17968 9 JD))&&(a7 JH 16 16 7 [(JF,7)])))&&((((a7 JM 16912 18992 9 JP)&&(a7 JQ 528 528 10 JT))&&(a7 FN 16 18 8 [(Bb,6)]))&&(a7 J0 AC Bo 10 J3)))&&((((a7 J4 16 16 11 [(FV,11)])&&(a7 AI 16 17 7 [(zC,6)]))&&(a7 Hv 16 16 8 [(Ht,8)]))&&(a7 Kf 16 16 6 [(zT,6)])))=true:=by decide +kernel
lemma Xt:(((((((a7 Kh 16 17 8 [(Kf,7)])&&(a7 In 16 17 12 [(JU,11)]))&&(a7 In 16 16 12 [(J7,12)]))&&(a7 In Cr Ks 12 Kr))&&((((a7 FY 16 16 7 [(Cd,7)])&&(a7 DX 16 16 7 [(Cd,7)]))&&(a7 Kx Du KB 9 KA))&&(a7 Ax AC KH 9 KG)))&&((((a7 KK Jv KO 11 KN)&&(a7 KP 16 16 12 [(KK,12)]))&&(a7 KS 16 16 9 [(BS,9)]))&&(a7 DL AC Bo 9 KW)))&&((((a7 KX 528 528 10 K0)&&(a7 JA 16 16 9 [(BS,9)]))&&(a7 DL AC K2 9 K1))&&(a7 KX 528 528 10 K3)))=true:=by decide +kernel
lemma Xu:(((((((a7 K5 Cr K9 9 K8)&&(a7 La 16 16 8 [(Hk,8)]))&&(a7 Lf 16 16 6 [(Ld,6)]))&&(a7 Kx Cr Ig 8 Li))&&((((a7 Lj 16 16 8 [(zJ,8)])&&(a7 Lm AC KH 10 Lp))&&(a7 Lr 528 560 9 Lv))&&(a7 Lw 16 16 8 [(Jy,8)])))&&((((a7 KP 16 17 12 [(KX,11)])&&(a7 KP Cb LE 12 LD))&&(a7 Lm 16 16 10 [(K5,10)]))&&(a7 Al 16 17 8 [(BN,7)])))&&((((a7 CG 16 16 6 [(zC,6)])&&(a7 Lw 16 16 7 [(Hg,7)]))&&(a7 LL 16 16 7 [(LK,7)]))&&(a7 LO 16 16 7 [(DX,7)])))=true:=by decide +kernel
lemma Xv:(((((((a7 LQ 16 16 7 [(Au,7)])&&(a7 LT Du LX 9 LW))&&(a7 LZ 16 16 8 [(LY,8)]))&&(a7 KP 16 17 12 [(Lm,11)]))&&((((a7 KP Cr Mb 12 Ma)&&(a7 Mf 16912 17969 10 Mi))&&(a7 Ml 16 16 11 [(Mj,11)]))&&(a7 Mt AC Bo 10 Mw)))&&((((a7 Cy Cr Ig 8 Mx)&&(a7 Dq 16 16 7 [(CG,7)]))&&(a7 De 16 16 6 [(Cd,6)]))&&(a7 Cm 16 16 7 [(De,7)])))&&((((a7 yZ 16 16 6 [(yX,6)])&&(a7 Mz 16 16 7 [(My,7)]))&&(a7 MB AC KH 9 ME))&&(a7 La 16 16 7 [(Hk,7)])))=true:=by decide +kernel
lemma Xw:(((((((a7 LZ 16 16 7 [(Ku,7)])&&(a7 MH 16 16 7 [(Lf,7)]))&&(a7 ML 528 528 7 MN))&&(a7 MP Du LX 9 MR))&&((((a7 MV Jv M0 11 MZ)&&(a7 Lm AC M2 10 M1))&&(a7 MV 16 16 11 [(Lm,11)]))&&(a7 MB 528 528 10 M3)))&&((((a7 Dq 16 16 8 [(De,8)])&&(a7 M6 16 16 8 [(Bf,8)]))&&(a7 Nc 16 16 8 [(MJ,8)]))&&(a7 Nh 528 528 8 Nk)))&&((((a7 MV 16 17 12 [(MB,11)])&&(a7 MV No Np 12 Nn))&&(a7 MB 16 16 10 [(Dq,10)]))&&(a7 Nq 16 16 10 [(HL,10)])))=true:=by decide +kernel
lemma Xx:(((((((a7 MV 528 528 11 Nt)&&(a7 Cy 16 16 9 [(AI,9)]))&&(a7 MB 528 528 10 Nu))&&(a7 MV 16 16 11 [(MB,11)]))&&((((a7 AI 16 16 6 [(zC,6)])&&(a7 Nx 16 16 7 [(Nv,7)]))&&(a7 NA AC KH 9 NE))&&(a7 K5 CC NL 8 NK)))&&((((a7 MV E7 NO 11 NN)&&(a7 AR 16 17 8 [(CV,7)]))&&(a7 Nx 528 560 9 NT))&&(a7 Cm 16 17 8 [(GR,7)])))&&((((a7 Iq 16 16 10 [(Jg,10)])&&(a7 NV 16 16 10 [(C5,10)]))&&(a7 Ih 528 528 11 NX))&&(a7 Iu 16 16 10 [(Cy,10)])))=true:=by decide +kernel
lemma Xy:(((((((a7 Iq 16 16 10 [(Ic,10)])&&(a7 Ih 528 528 11 NZ))&&(a7 JQ 16 16 10 [(JA,10)]))&&(a7 Ih 528 528 11 Oa))&&((((a7 Ih 16 16 11 [(JQ,11)])&&(a7 Ob 16 16 10 [(JA,10)]))&&(a7 Of 16912 17968 8 Oi))&&(a7 Al 16 16 6 [(BK,6)])))&&((((a7 Dm 16 16 6 [(Dk,6)])&&(a7 Ob Du Om 10 Ol))&&(a7 Ob 16 16 10 [(HL,10)]))&&(a7 Ob 528 528 10 On)))&&((((a7 Ob He Oq 10 Op)&&(a7 Hv 16 16 7 [(AI,7)]))&&(a7 Os AC AD 9 Ov))&&(a7 HF 16 16 7 [(yZ,7)])))=true:=by decide +kernel
lemma XA:(((((((a7 Hm 16 16 7 [(Hg,7)])&&(a7 Iu AC KH 9 Oy))&&(a7 zT 0 0 4 dk))&&(a7 Ar 16 16 5 [(Aq,5)]))&&((((a7 Kh 16 17 7 [(IS,6)])&&(a7 Jk 16 16 7 [(OA,7)]))&&(a7 NV Cb OF 9 OE))&&(a7 HU 16 17 7 [(OG,6)])))&&((((a7 Cx 0 0 4 dk)&&(a7 OM Cb OP 9 OO))&&(a7 JM 16 16 7 [(BS,7)]))&&(a7 Dm 16 16 5 [(OR,5)])))&&((((a7 IC 16 17 7 [(Oj,6)])&&(a7 Lr 16 16 7 [(Lq,7)]))&&(a7 Jb Cb OV 9 OU))&&(a7 II CC Pa 9 OZ)))=true:=by decide +kernel
lemma XB:(((((((a7 Ih E7 Pd 11 Pc)&&(a7 Pf 16 16 11 [(Pe,11)]))&&(a7 NA 16 16 10 [(Mo,10)]))&&(a7 Ml 16 16 10 [(Pj,10)]))&&((((a7 Pf 528 528 11 Pk)&&(a7 Pl 16 16 10 [(Mt,10)]))&&(a7 Pf 528 528 11 Po))&&(a7 NA Cr Pq 10 Pp)))&&((((a7 Pf 16 16 11 [(NA,11)])&&(a7 Ml 16 16 10 [(Lr,10)]))&&(a7 Pf 16 16 11 [(Ml,11)]))&&(a7 Mj 16 16 9 [(KI,9)])))&&((((a7 Ml 528 528 10 Pt)&&(a7 Pl 528 528 10 Pw))&&(a7 Pf 16 16 11 [(Pl,11)]))&&(a7 GS 16 16 7 [(AI,7)])))=true:=by decide +kernel
lemma XC:(((((((a7 Pl AC PA 9 Pz)&&(a7 Mj 16 16 7 [(KI,7)]))&&(a7 Pf Jv PD 11 PC))&&(a7 PE 528 528 12 PH))&&((((a7 PJ 528 528 10 PM)&&(a7 PN 16 16 11 [(PJ,11)]))&&(a7 PT 16 16 12 [(PQ,12)]))&&(a7 PZ Cr Qc 10 Qb)))&&((((a7 Qd 16 16 11 [(PZ,11)])&&(a7 PZ 16 16 10 [(J0,10)]))&&(a7 Qg 528 560 11 Qj))&&(a7 Ql 16 16 10 [(FV,10)])))&&((((a7 Qp 16 16 8 [(CG,8)])&&(a7 Qv 528 528 7 Qy))&&(a7 QC 16 16 10 [(Qo,10)]))&&(a7 QC Du QH 10 QG)))=true:=by decide +kernel
lemma XD:(((((((a7 Qg 528 528 11 QK)&&(a7 QN 16912 18992 9 QQ))&&(a7 G2 Cb QT 11 QS))&&(a7 Qg 16 15 11 [(PQ,12)]))&&((((a7 Qg 16 16 12 [(PQ,12)])&&(a7 G2 16 16 10 [(Ct,10)]))&&(a7 QU 16 16 10 [(Cy,10)]))&&(a7 Qg 528 528 11 QY)))&&((((a7 Qg 16 16 11 [(PZ,11)])&&(a7 PZ AC KH 9 Ra))&&(a7 QN AC GI 8 Rd))&&(a7 Qg Du Ri 11 Rh)))&&((((a7 Rj 16 16 10 [(Cm,10)])&&(a7 Rm 16 16 10 [(Jg,10)]))&&(a7 Qg 528 528 11 Rp))&&(a7 Qg He Rt 11 Rs)))=true:=by decide +kernel
lemma XE:(((((((a7 BD 16 17 7 [(Bp,6)])&&(a7 PJ 16 16 8 [(BD,8)]))&&(a7 Rv 16 16 8 [(Ru,8)]))&&(a7 PN AC GW 10 Ry))&&((((a7 ER 16 16 7 [(F6,7)])&&(a7 QC Du LX 9 RD))&&(a7 RE 16 16 8 [(OH,8)]))&&(a7 RI 16 16 8 [(RH,8)])))&&((((a7 RM 16 16 7 [(DX,7)])&&(a7 RP 16 16 8 [(RM,8)]))&&(a7 RS Cr RW 10 RV))&&(a7 RZ 16 16 12 [(PN,12)])))&&((((a7 RZ 16 15 12 [(PT,13)])&&(a7 RZ 16 16 12 [(Qd,12)]))&&(a7 RZ Jv R4 12 R3))&&(a7 Sa Cr Se 10 Sd)))=true:=by decide +kernel
lemma XF:(((((((a7 Sj AC Sm 10 Sl)&&(a7 Sn AC Ss 10 Sr))&&(a7 Sv 16 16 6 [(Su,6)]))&&(a7 Sy AC SB 10 SA))&&((((a7 SC 16 16 9 [(Al,9)])&&(a7 C5 16 16 9 [(Al,9)]))&&(a7 Bv 528 561 8 SI))&&(a7 ED AC Bo 10 SN)))&&((((a7 SP 16 16 11 [(ED,11)])&&(a7 AI 16 17 8 [(Fz,7)]))&&(a7 HL AC AD 10 SX))&&(a7 OM 16 16 11 [(CE,11)])))&&((((a7 zJ 16 17 8 [(zH,7)])&&(a7 Hm Cr S1 10 S0))&&(a7 Dd AC Bo 10 S4))&&(a7 QC AC GI 11 S8)))=true:=by decide +kernel
lemma XG:(((((((a7 Hy Cr Th 10 Tg)&&(a7 Os 16 16 11 [(Hy,11)]))&&(a7 QN Du Tl 10 Tk))&&(a7 Iu Cr To 11 Tn))&&((((a7 KS Cr Tt 10 Ts)&&(a7 Tw 16 16 11 [(Tu,11)]))&&(a7 TA 16 16 11 [(DQ,11)]))&&(a7 TE AC Bo 10 TG)))&&((((a7 TH 16 16 11 [(TE,11)])&&(a7 Hm 16 17 8 [(Hg,7)]))&&(a7 GE Cr TL 10 TK))&&(a7 TM 16 16 11 [(GE,11)])))&&((((a7 TP 16 16 10 [(DL,10)])&&(a7 Iu 16 16 10 [(Ow,10)]))&&(a7 Jb 16 16 10 [(JM,10)]))&&(a7 TS 16 16 10 [(K5,10)])))=true:=by decide +kernel
lemma XH:(((((((a7 Bk 16912 17968 9 TX)&&(a7 TY 16 16 10 [(Bk,10)]))&&(a7 DL AC K2 9 T2))&&(a7 TY 528 528 10 T3))&&((((a7 TY 16 16 10 [(ED,10)])&&(a7 TY 528 528 10 T4))&&(a7 TY No T7 10 T6))&&(a7 Ax Cr Gi 8 T8)))&&((((a7 EV He Ub 11 Ua)&&(a7 Uc 528 528 10 Ue))&&(a7 GE 528 528 9 Uf))&&(a7 TA CC Ui 9 Uh)))&&((((a7 Uj 528 528 10 Ul)&&(a7 Un 528 528 7 Uq))&&(a7 Lj 528 528 7 Us))&&(a7 Sa He Uy 9 Ux)))=true:=by decide +kernel
lemma XI:(((((((a7 UA AC UD 9 UC)&&(a7 SP Du UJ 9 UH))&&(a7 TE 16 16 10 [(Mf,10)]))&&(a7 TE He UO 9 UN))&&((((a7 Bk 528 528 8 UP)&&(a7 UQ UT UU 12 US))&&(a7 JM 16 16 9 [(BS,9)]))&&(a7 Hm 16 16 8 [(UV,8)])))&&((((a7 JM 16 17 8 [(BS,7)])&&(a7 Ar 16 16 6 [(Aq,6)]))&&(a7 Kh 16 17 8 [(IS,7)]))&&(a7 Hm 528 593 8 UY)))&&((((a7 Jb Cb U1 10 U0)&&(a7 U5 16 16 9 [(IC,9)]))&&(a7 U5 528 561 9 U7))&&(a7 U5 AC U9 9 U8)))=true:=by decide +kernel
lemma XJ:(((((((a7 Va 16 16 11 [(Jb,11)])&&(a7 Va 16 15 11 [(B7,12)]))&&(a7 Va CC Vg 11 Vf))&&(a7 Iq Cb Vi 10 Vh))&&((((a7 Bb 0 0 4 dk)&&(a7 Vn 16 19 8 [(Vm,5)]))&&(a7 G2 16 17 10 [(Vn,9)]))&&(a7 G2 Cr Vs 10 Vr)))&&((((a7 Vu 16 16 7 [(Cv,7)])&&(a7 Vx Du VB 9 VA))&&(a7 VD Cr VG 10 VF))&&(a7 VH 528 528 11 VJ)))&&((((a7 Sn AC GW 9 VK)&&(a7 KK 16 16 10 [(KS,10)]))&&(a7 KK VO VP 10 VN))&&(a7 Bk Cr VS 9 VR)))=true:=by decide +kernel
lemma XK:(((((((a7 VT 16 16 9 [(Al,9)])&&(a7 VY CC V1 10 V0))&&(a7 V2 16 16 6 [(DS,6)]))&&(a7 GE Cb V6 10 V5))&&((((a7 Al 16 17 7 [(BK,6)])&&(a7 Ax CC Wb 9 Wa))&&(a7 Mz 16 16 8 [(Dm,8)]))&&(a7 Mj 16 16 8 [(KI,8)])))&&((((a7 EV 16 17 12 [(CP,11)])&&(a7 EV UT Wg 12 Wf))&&(a7 Wh 16 16 11 [(TS,11)]))&&(a7 TS 16 16 10 [(Nx,10)])))&&((((a7 TS 16 16 10 [(M4,10)])&&(a7 Wl 16 16 10 [(Bk,10)]))&&(a7 Wh 16 16 11 [(Wl,11)]))&&(a7 TS 528 528 10 Wo)))=true:=by decide +kernel
lemma XL:(((((((a7 TP 528 528 10 Wp)&&(a7 Wh 528 528 11 Wq))&&(a7 Wl 528 528 10 Ws))&&(a7 Wh 528 528 11 Wt))&&((((a7 TS 16 16 10 [(GS,10)])&&(a7 Bk 16 16 9 [(AM,9)]))&&(a7 Wl 528 560 10 Wu))&&(a7 Wh Du Ww 11 Wv)))&&((((a7 KP 16 16 11 [(KK,11)])&&(a7 KP 16 16 11 [(KX,11)]))&&(a7 La 16 16 8 [(Wx,8)]))&&(a7 Lm AC KH 10 Wy)))&&((((a7 KP 16 16 11 [(Lm,11)])&&(a7 TP Cr WB 10 WA))&&(a7 KP 16 16 11 [(TP,11)]))&&(a7 Lm 16 16 10 [(Dq,10)])))=true:=by decide +kernel
lemma XM:((((((a7 AE 16 16 10 [(DB,10)])&&(a7 KP 528 528 11 WC))&&(a7 KP 16 16 11 [(Ml,11)]))&&((((a7 JA 16 16 7 [(Nf,7)])&&(a7 KP Cb WE 11 WD))&&(a7 C5 528 528 8 WF))&&(a7 c9 Cr WJ 14 WI)))&&(((a7 c9 He WL 14 WK)&&(a7 c9 He WO 14 WN))&&(a7 c9 CC WQ 14 WP)))&&((((a7 c9 No WS 14 WR)&&(a7 c9 CC WU 14 WT))&&(a7 c9 WW WX 14 WV))&&(a7 c9 WZ Xa 14 WY)))=true:=by decide +kernel
lemma XN:(((((((X (Y 0x8e28978965d25918ce88d30a7885c75844824412c0) y5 yZ zA y3)&&(X (Y 0x8e28a189184f8ce88d84c3cb30a2c94483c72c63441c32421410c0) zB yZ zA y3))&&(X (Y 0x6da6156d46d355268e60d54c309488247) zH zC zI zD))&&(a6 y3 zI))&&((((X (Y 0x8e18db85a7985d42c86856c3142600) zN zJ zA y3)&&(X (Y 0x60b685200) zT zT zI zU))&&(X (Y 0x2c86856c3742600) zX zX Aj y3))&&(X (Y 0x75874b2c8686685202080) zT zT Ak zU)))&&((((a6 Am Ak)&&(X (Y 0x5d45125d150e48c60b7486861852c2200) Ap Al Aj Am))&&(X (Y 0x6d860b2466852030c0) Aq zT zI zU))&&(X (Y 0x5d42c86856c3742) Ar Ar Aj y3)))&&((((X (Y Aw) Au zJ Av zI)&&(a6 Aj Av))&&(a6 AJ zD))&&(X (Y AO) AM AI AN AJ)))=true:=by decide +kernel
lemma XO:(((((((X (Y 0x75a6977534d148e68d50c6085c7446) AP zC AQ zD)&&(a6 AS AQ))&&(X (Y AV) AR AR AN AS))&&(X (Y 0x59459240e50d40c30a4884872822011c0) AZ AW A6 AQ))&&((((a6 A7 A6)&&(X (Y 0x75c7177547135d149060e5cd4ca4482c7346) Ba AI AN A7))&&(X (Y 0x58f4cd48c34a289304103181) Bd Bb Be Bc))&&(a6 A7 Be)))&&((((X (Y Bj) Bi Bf AN A7)&&(a6 Br Be))&&(X (Y Bj) Bi Bf AS Br))&&(X (Y 0x5d344d4cc38b2c7506) Bs zC Ak zD)))&&((((a6 Br Ak)&&(X (Y 0x7175d45d249060e5ca748446) Bt AR AS Br))&&(X (Y 0x5d65d344d40b34a3882c7306) AM AI AS A7))&&(X (Y 0x487501200) Bp Bp Ak Be)))=true:=by decide +kernel
lemma XP:(((((((X (Y 0x8df7de8d45d348b7c84874c57824c11c0) By Bv Be Ak)&&(X (Y BA) Bz Bp Be Be))&&(X (Y BC) BB Bp Be Be))&&(X (Y BJ) BH BD Be Be))&&((((X (Y BM) BK Bp BL Be)&&(X (Y BO) BN Bp BL Be))&&(X (Y BQ) Ap Al Be BL))&&(X (Y 0x75a6987546936124d150c448387306505202141080) BK Bp zI Be)))&&((((X (Y 0x75a7546936124d144e4cc38b4475063823012c0) BN Bp zI Be)&&(X (Y BT) BS Al Be zI))&&(X (Y 0x69965869764b487605501200) BU Bv Be Ak))&&(X (Y 0x7596587545d348b6484874c56024c11c0) BV Bv Be Ak)))&&((((X (Y 0x81f7de81d7db79a6986947524d148f60e38c608387686185303602301600) BZ BW Be zI)&&(X (Y 0x8df8de7dd8db7da79975779375279164f5ce4cc38b3876864852c31c2180) B6 BW Be zI))&&(X (Y Ce) Cd zC Be zD))&&(X (Y Ck) Cj yX a3 a3)))=true:=by decide +kernel
lemma XQ:(((((((X (Y 0x49058d4cc4ca4875865844c1480) Cl yX a3 a3)&&(X (Y 0x5d358f44d34a4c92c7185304483141) Ct Cm Av Be))&&(X (Y 0x59338d34a388306101) Cu AW A6 Bc))&&(X (Y Cw) Cv Bf Bc A6))&&((((X (Y 0x59359249040d40c50a2883872822011c0) AZ AW Bc AQ)&&(X (Y 0x34c2021811c0) Cx Cx Bc Ak))&&(X (Y CF) CE Cy Av Bc))&&(a6 CH zD)))&&((((X (Y CM) CK CG CL CH)&&(a6 CN Bc))&&(X (Y 0x44d3cc2c72461410c0) CO yZ CL CN))&&(a6 CL Av)))&&((((X (Y AO) Bs zC a3 a3)&&(X (Y BO) BN Bp a3 a3))&&(X (Y CW) CV Bp a3 a3))&&(X (Y 0x75c71a69871775469269175074e50c74b44a2c85c6) Bt AR a3 a3)))=true:=by decide +kernel
lemma XR:(((((((X (Y CW) CV Bp Be Be)&&(X (Y 0x5d65924915905cd44c44a5874864844412c0) CY yX a3 a3))&&(X (Y C0) Bk Bk Av Be))&&(X (Y 0x71a71469361249040e408387306504101200) C1 Bp Ak Be))&&((((X (Y C3) C2 Cx Ak Ak)&&(X (Y C3) C4 yX a3 a3))&&(X (Y Dc) C5 C5 Av Ak))&&(X (Y 0x75b6d844f3cc2461852842c32020c0) Dd C5 Av Ak)))&&((((X (Y 0x55450e38d50c309487383501200) Cd zC Bc zD)&&(X (Y Dj) Di De zD Bc))&&(X (Y Dl) Dk AW zD Bc))&&(X (Y 0x55451254e50d48c3492482473863832020c1080) Do Cx zD Ak)))&&((((X (Y 0x55451254f48e54d38c5084873c63832020c1080) Dp Cx zD Ak)&&(X (Y Ce) Cd zC a3 a3))&&(X (Y 0x5d355144d48b3092c7505383141200) DB Dq Av zD))&&(X (Y 0x75a6997577556546935124d168f60e44c6496075c6503441380) DC De AQ Bc)))=true:=by decide +kernel
lemma XS:(((((((X (Y DE) DD Bf AQ A6)&&(X (Y 0x75969164e74d74c64b6483876866424412c0) DI Cx AQ Ak))&&(X (Y DK) DJ zC a3 a3))&&(X (Y DR) DQ DL Av AQ))&&((((X (Y 0x75b75a7575d55d47536d268e5cd54c5053833821410c0) DS AW zI AQ)&&(X (Y DU) DT Cx zI Ak))&&(X (Y BA) Bz Bp a3 a3))&&(X (Y 0x5d42c86856c3742600) Ax Ax Av zI)))&&((((X (Y EB) EA DX a3 a3)&&(X (Y EE) ED DL a3 a3))&&(X (Y EG) EF AR a3 a3))&&(X (Y EI) EH Bf a3 a3)))&&((((X (Y 0x75b5d544f2c92c5284243202) EO EJ a3 a3)&&(X (Y EQ) EP DF zD AQ))&&(X (Y EU) ER ER Av zD))&&(X (Y Fw) zO zO E9 zA)))=true:=by decide +kernel
lemma XT:(((((((a6 CH zI)&&(X (Y 0x7175d55545ca7482455446c2) Fx Ar Fy CH))&&(X (Y FA) Fz zC zD zD))&&(X (Y FD) FC AI A6 zD))&&((((X (Y 0x71b71a7146d369240d3cc34a309388287246) FE zC BL zD)&&(X (Y 0x75a75471369245040e44d40c308347386305344382) FG zC BL zD))&&(a6 Fy A6))&&(a6 Fy BL)))&&((((X (Y FL) C5 Dd Fy Fy)&&(X (Y 0x40d34a3c9287306101) FM Bb A6 Bc))&&(X (Y 0x5d65925915cf58d44b34a4894471853042c3141) FO FN AS A7))&&(X (Y 0x44d2c7286345304382141400) FP yZ AS CN)))&&((((X (Y 0x5d65d340e44a408387306144141) FQ Bf AS A7)&&(X (Y 0x8df7de7975d68d45d34d188e58d48b30a7c84877854c43421c0) FV CE FW AS))&&(X (Y 0x6d96156d464e60d54c309248487) FX zC Bc zD))&&(a6 FZ Be)))=true:=by decide +kernel
lemma XU:(((((((a6 FZ Bc)&&(X (Y 0x7596d87156524d165064f3cc3c93075465452446c31010c0) F3 FY F4 FZ))&&(X (Y F7) F6 De F4 FZ))&&(X (Y Gb) Ga De F4 FZ))&&((((a6 Gc zD)&&(a6 Gc Ak))&&(X (Y Gg) Gf DF F4 Gc))&&(X (Y EQ) EP DF F4 Gc)))&&((((X (Y 0x44d40b34a3c92c7306144141) Gj FN AS A7)&&(X (Y 0x59248f48d48c34a4c9304483181) Gk Cf Bc Be))&&(X (Y 0x5955d344d2892c73453c4403141) Go Gl AS CN))&&(X (Y 0x5955d34d24d14504cf48d34c54a5494473c63042c3181) Gp Gl AS CN)))&&((((X (Y CF) Gq De Av Bc)&&(X (Y F7) F6 De AQ Bc))&&(a6 AS Av))&&(X (Y Fw) zO zO A7 AS)))=true:=by decide +kernel
lemma XV:(((((((X (Y 0x4cc387506) zC zC Ak zD)&&(X (Y Gg) Gf DF AQ Ak))&&(X (Y Gb) Ga De AQ Be))&&(X (Y Gw) Gv zC AQ zD))&&((((X (Y EU) ER ER A6 AQ)&&(X (Y GA) Gy AR Gz AS))&&(X (Y EG) EF AR Gz AS))&&(X (Y 0x59351249050f40e54d50c4083c75065043830c1200) GB CG Gz CH)))&&((((a6 Gz A6)&&(X (Y GK) GJ AI A6 zD))&&(X (Y 0x5d34cf44d40b5892c7305184483141) Ct Cm A6 Be))&&(X (Y GQ) GP De zD Bc)))&&((((X (Y 0x55359258f48d3cc3ca549307246484303181) GR Gl zD Bc)&&(X (Y GY) GX GS A6 zD))&&(X (Y GZ) Ba AI A6 zD))&&(X (Y Gb) Ga De A6 Bc)))=true:=by decide +kernel
lemma XW:(((((((X (Y 0x75c71b7186d66d57547136cf60e5cd48b4ca3495884872c3282181) G0 Dm A6 zD)&&(X (Y 0x59559455349050f40e3cd50c508387206504383200) G1 zC A6 zD))&&(X (Y 0x6d86d65957146d349060e58d3cc5484073c6) Gv zC A6 zD))&&(a8 A6 cY Ha))&&((((a6 Ha A6)&&(X (Y Hh) Hg CG zI Ak))&&(X (Y Hj) Hi DF zI Ak))&&(X (Y EI) EH Bf zI Be)))&&((((X (Y Hl) Hk zJ zI zI)&&(X (Y Hr) Hq Hm Be zI))&&(X (Y 0x59459340e40d50c34a2882874c6) Fz zC Ak zD))&&(X (Y Hu) Ht AI Be Ak)))&&((((X (Y Hz) Hy Hv Be Be)&&(X (Y HB) HA Hv Be Be))&&(X (Y HD) HC AI Be Ak))&&(X (Y 0x8a081f7de89b81a7d879555250a5492482076865442430c22416c0) HE zJ Be zI)))=true:=by decide +kernel
lemma XX:(((((((X (Y FA) Fz zC a3 a3)&&(X (Y Hz) HL Cy Be Be))&&(X (Y GA) Gy AR a3 a3))&&(X (Y Dc) C5 C5 Be zU))&&((((X (Y HO) HN CG Be Be)&&(X (Y HT) HS Bf Be Ak))&&(X (Y 0x89e40c286445304382341100) HX HU Be Be))&&(X (Y 0x75875665461349158d34c48b34a3084874c52c41424c11c0) HY Bf a3 a3)))&&((((X (Y 0x75c7567146536122c85055841424c1480) HZ Bf a3 a3)&&(X (Y 0x7547136124d149044e40d50c348307386345304380) Ia zC a3 a3))&&(X (Y 0x71975471365251149044e4cd40c2c8286) Ib zC a3 a3))&&(X (Y Io) In Ih Be Be)))&&((((X (Y 0x75c75671465361251149044e4cd58c2c8286) Ip AI AQ zD)&&(X (Y 0x71160b30a6453441c0) Ic Ic A6 AQ))&&(X (Y 0x8e089f7de89d75c7597567146536127d149044e4cd34c78b30a2c8487306) HA Hv A6 Be))&&(X (Y HD) HC AI Bc zD)))=true:=by decide +kernel
lemma XY:(((((((X (Y 0x7d488e58d30a788487) Hv Hv Bc zD)&&(X (Y Hz) Iy Iu Bc Bc))&&(X (Y 0x71a75571469365251149044f54e40d40c50a2c92483872862455441430c23c1100) Iz Dq A6 zD))&&(X (Y IB) IA Dm zU zD))&&((((X (Y 0x8e089d7da7198cb7ca2c87477c56441c2641) IC IC A6 zU)&&(X (Y 0x8e28df8d48937d24914904cd40b40a4484874063422c1280) IF Bp A6 Be))&&(X (Y IG) zH zC a3 a3))&&(X (Y 0x8e28dd89c8db89a8988157547126916d060e449408386505544143482100) IH zJ a3 a3)))&&((((X (Y EI) EH Bf zD A6)&&(X (Y IP) IN Hm A6 zD))&&(X (Y Hr) Hq Hm A6 zD))&&(X (Y 0x5d55545d355250d48c38b5094883054830c21410c0) IQ AW zD Bc)))&&((((X (Y IT) IS Ar A6 zD)&&(X (Y IV) IU zJ a3 a3))&&(X (Y 0x8e28de8d67d449058e58c40b30a788487306285284882581400) I9 IW a3 a3))&&(X (Y 0x8e08de89d8dc71a8d97188d67d475271068e64c78b30a4884873066042c21c0) Ja IW a3 a3)))=true:=by decide +kernel
lemma XZ:(((((((X (Y Jh) Jg Cy A6 Be)&&(X (Y 0x71971669465361234a388407306101) HL Cy A6 Bc))&&(X (Y Jj) Ji zJ A6 zI))&&(X (Y 0x8de75844c2c62c5284202180) Js Jp A6 A6))&&((((a8 A6 cZ Jt)&&(a6 Jt Bc))&&(X (Y Io) In Ih A6 A6))&&(X (Y 0x75a6996587546936524cc60b3875066024412c0) Jx CG BL Ak)))&&((((X (Y Jz) Jy Bf BL Be)&&(X (Y JE) JA JA Ak BL))&&(X (Y BT) BS Al Ak BL))&&(X (Y JG) JF Bp AQ Be)))&&((((X (Y 0x8e27de7d679479249058e58c40b788487306585584882581400) JK JH Ak AQ)&&(X (Y 0x81f7da7d97988147d3792608487682641600) JL Bp Ak Be))&&(X (Y Io) JU JQ JV Ak))&&(X (Y 0x8a185f8968547d34d24904cf58e4cd58c58a309408487586284403581) JW AI A7 Br)))=true:=by decide +kernel
lemma Ya:(((((((X (Y JY) JX Bf A7 Br)&&(X (Y 0x8e185184f8ce88d84c3cb3494483c72c62854032421410c0) zB yZ A7 CN))&&(X (Y 0x45044f40d44c40b30a3493c72c63c5344403301140) JZ FN A7 CN))&&(X (Y 0x85e5d65935d25cf3cc5892464c5484303181) FV J0 A7 A7))&&((((X (Y 0x8e18df7de7dc7da8d96d76966548d35d28cf88e58d8cc8cb30a5c97884875c64442c38c25c1) J7 J4 J8 A7)&&(X (Y 0x85e7db7da6997166d469365288e58d3cc30a788487246) J9 Hv JV Be))&&(X (Y Kb) Ka JM JV Ak))&&(X (Y 0x89185084f8ce88d84c40b2c94483c72c63051842421410c0) zB yZ Kc y3)))&&((((X (Y Hu) Ht AI Kd zI)&&(X (Y 0x8a18e085e75c6d97567146d365251149058f44e4cd3cc2892c8246) Ke Hv Kd Kd))&&(X (Y Kb) Kk Kh JV Ak))&&(a8 Kc cP Kl)))&&((((a6 Kl Be)&&(a8 Kc di Km))&&(a6 Km A6))&&(a8 Kc b9 Kn)))=true:=by decide +kernel
lemma YA:(((((((a6 Kn JV)&&(a8 Kc cU Kq))&&(a6 Kq J8))&&(a6 Kc JV))&&((((a6 Kc Kd)&&(X (Y 0x54e38d38c309487383501200) Kt CG Be Ak))&&(X (Y IG) zH zC Be zD))&&(X (Y Kv) Ku Bf Be Ak)))&&((((X (Y 0x6da6d96986d75d468b2c8645603501200) Kw DX Be Be)&&(X (Y KD) KC Kx Be Be))&&(X (Y CM) CK CG Be Ak))&&(X (Y KF) KE CG Be Ak)))&&((((X (Y KJ) KI Al Be zI)&&(X (Y KV) KS KS Ak Be))&&(X (Y DE) DD Bf Ak Be))&&(X (Y EB) EA DX Ak Be)))=true:=by decide +kernel
lemma YB:(((((((X (Y JE) JA JA zI Be)&&(X (Y 0x75a6977547535d248e68d44c6085c7446) AP zC zI zD))&&(X (Y K4) FX zC Be zD))&&(X (Y 0x6d24cf64c509387686) K5 K5 zI Be))&&((((X (Y Kv) Ku Bf a3 a3)&&(X (Y DK) Ld Bp a3 a3))&&(X (Y K4) FX zC a3 a3))&&(X (Y FL) Lq Al zI zI)))&&((((X (Y LA) Lz Lw zI BL)&&(a8 zI cY LB))&&(a6 LB Ak))&&(a8 zI cZ LC)))&&((((a6 LC zI)&&(X (Y 0x4cf48e54d50c6496086c7686) K5 K5 BL Be))&&(a6 LF BL))&&(X (Y FL) Lq Al LG LF)))=true:=by decide +kernel
lemma YC:(((((((X (Y 0x5d55d46cb6897482452032c2) Ar Ar LG y3)&&(X (Y LI) LH De LG FZ))&&(X (Y KD) KC Kx a3 a3))&&(X (Y Hh) Hg CG a3 a3))&&((((X (Y 0x75b6da5d55547524d14cf3ce64c50b5093876862c52421c1180) LJ Lw a3 a3)&&(X (Y 0x75a2c86856c3142641600) LK Lf a3 a3))&&(X (Y Aw) Au zJ a3 a3))&&(X (Y 0x6da6997166d46936522460c0) LY Bf Be Be)))&&((((X (Y L3) L2 LZ BL Be)&&(a8 LG cP L4))&&(a6 L4 Be))&&(a8 LG dg L5)))&&((((a6 L5 zI)&&(a8 LG b9 L6))&&(a6 L6 BL))&&(a8 LG cU L9)))=true:=by decide +kernel
lemma YD:(((((((a6 L9 BL)&&(a6 LG BL))&&(X (Y 0x75c71b7586176956946cb50a5496c86862455446c30c26c0) IS Ar A7 CH))&&(X (Y BA) Mc Bf A7 A7))&&((((X (Y Me) Md Bf A7 A7)&&(X (Y 0x71b7196587175955934d260b48a4895084871c6685204203501040) Mj Mf Mk A7))&&(X (Y 0x8e28e18df89c85b7da8d989188e44d84b3ca8482c78c54442c38c2141) Mo J0 J8 A7))&&(X (Y 0x75b6d97566d465349158d48b3ca2c93484872c64c52441c31424c10c0) Mp Bf Mq Br)))&&((((X (Y 0x75c6d97567146d36522c82465055844831424c10c0) Mr Bf Mq Br)&&(X (Y 0x75c6d97567146d365251149058f44e4cd3cc2892c8246) Ms AI Mq A7))&&(X (Y 0x44f44d44c2c92472c62452841c3181140) JZ FN Mq CN))&&(X (Y Cw) Cv Bf a3 a3)))&&((((X (Y Ck) My yZ a3 a3)&&(X (Y Hl) Hk zJ a3 a3))&&(X (Y MG) MF La a3 a3))&&(X (Y MK) MJ De a3 a3)))=true:=by decide +kernel
lemma YE:(((((((X (Y 0x7196d87175d46cb2c8685644603501200) MO ML a3 a3)&&(X (Y 0x71959340d40a3c9388347306101) MS MP a3 a3))&&(X (Y Hz) HL Cy a3 a3))&&(X (Y MT) Mo Cy a3 a3))&&((((X (Y 0x71959340f3ce4093c8387306101) MU Kx a3 a3)&&(X (Y 0x6546ce54d309608487) K5 K5 Ak Be))&&(X (Y 0x694653612487501200) Ld Bp Ak Be))&&(X (Y 0x59334a3c9388407306101) MB MB AQ Be)))&&((((X (Y M5) M4 Cm Be Be)&&(X (Y MT) Mo Cy Be Be))&&(X (Y MK) MJ De Be Bc))&&(X (Y Hl) Hk zJ AQ Be)))&&((((X (Y MG) MF La Be AQ)&&(X (Y DK) Nf CG Be Be))&&(X (Y 0x6da6996d46936523cc2460c0) Ng CG Be Be))&&(a8 Be b9 Nl)))=true:=by decide +kernel
lemma YF:(((((((a6 Nl Be)&&(a8 Be cU Nm))&&(a6 Nm AQ))&&(X (Y 0x54d309487383501200) Dq Dq Bc zD))&&((((X (Y Hz) HL Cy Bc Bc)&&(X (Y 0x71959334a3c9388407306101) MV MV AQ Be))&&(X (Y Nw) Nv AI a3 a3))&&(X (Y 0x6da6986d76946936125cf60e3cc60b4c95085073063c5383301200) NF DX a3 a3)))&&((((X (Y 0x6996986d76956536125cf48e54d4cc3cb389347306385343301200) NH DX a3 a3)&&(X (Y Dj) Di De a3 a3))&&(X (Y 0x6c3641600) NI De a3 a3))&&(X (Y LI) LH De a3 a3)))&&((((X (Y 0x6da6d96986d46124cf68e50c6c9687646603501380) NJ De a3 a3)&&(X (Y 0x71959340d34a3c9388287306) NM K5 a3 a3))&&(X (Y M5) M4 Cm a3 a3))&&(a8 a3 b9 zU)))=true:=by decide +kernel
lemma YG:(((((((a8 a3 cY Ak)&&(a8 a3 cP Be))&&(a8 a3 cZ Bc))&&(a8 a3 cU AQ))&&((((a8 a3 dg zI)&&(a8 a3 cV zD))&&(X (Y NP) J0 Cy JV Be))&&(X (Y 0x75b7175d574b5ca6892c8685504203202) Fx Ar NQ y3)))&&((((a6 NR Be)&&(X (Y 0x75c7186d775475249074f60e44c5cb2c87464455c42c3742) EF AR NQ NR))&&(X (Y FL) Dd C5 JV Ak))&&(X (Y Nw) Nv AI JV Ak)))&&((((X (Y 0x6da6966955947136d249054f48e68d58c54a4c9488507406383281200) NS De JV Bc)&&(X (Y KJ) KI Al JV BL))&&(X (Y MK) Cm Cm JV zD))&&(X (Y NU) M4 Cm JV zD)))=true:=by decide +kernel
lemma YH:(((((((X (Y 0x8e289f8d68947d379259144e58d48b30a2c84874c53441424c11c0) Jg Cy zU Bc)&&(X (Y NY) Cy Cy AQ Be))&&(X (Y Hz) Iy Iu AQ AQ))&&(X (Y Hz) Iy Iu BL zD))&&((((X (Y 0x71971669465361240d40a388347306101) Oe Bf a3 a3)&&(X (Y Jz) Jy Bf a3 a3))&&(X (Y BM) BK Bp a3 a3))&&(X (Y BT) BS Al a3 a3)))&&((((X (Y Dl) Dk AW Bc AQ)&&(X (Y Ok) Oj Dm zU Bc))&&(X (Y 0x75471369249050e64d64c40b50a4083874464022c1280) Oo CG a3 a3))&&(X (Y HB) HA Hv a3 a3)))&&((((X (Y HO) HN CG a3 a3)&&(X (Y Ox) Ow Hm a3 a3))&&(X (Y Hz) Iy Iu a3 a3))&&(X (Y Oz) Aq zT a3 a3)))=true:=by decide +kernel
lemma YI:(((((((X (Y IT) IS Ar a3 a3)&&(X (Y 0x89e8914508ce88d40b7884473051842c2141) OA yZ a3 a3))&&(X (Y 0x8de75c71a75671469244c2c6185284202140) OB IW a3 a3))&&(X (Y OD) OC CG a3 a3))&&((((X (Y C3) FP yZ a3 a3)&&(X (Y CF) CE Cy a3 a3))&&(X (Y 0x8d47d37922c85051424c1480) OG Bp a3 a3))&&(X (Y OI) OH HU a3 a3)))&&((((X (Y 0x8e289f7de7d459159078e5cd40c58b5084874064451448c21012c0) OJ HU a3 a3)&&(X (Y 0x8e081e8db81a7985d569461255148e50c6cb4496086863833022c0) OK zJ a3 a3))&&(X (Y JG) JF Bp a3 a3))&&(X (Y 0x45044d40c34b30a3882c7286305344382141100) OL Cx a3 a3)))&&((((X (Y 0x8e28de7d75d65945928ce5cd44c40b30a788487306285284882581400) OQ OM a3 a3)&&(X (Y IP) IN Hm a3 a3))&&(X (Y Hr) Hq Hm a3 a3))&&(X (Y Ck) OR Cx a3 a3)))=true:=by decide +kernel
lemma YJ:(((((((X (Y Ok) Oj Dm a3 a3)&&(X (Y FL) Lq Al a3 a3))&&(X (Y 0x75c71b75975865761555168f54e6cb50a3c96c83876862455446c30c23c16c0) OT Lr a3 a3))&&(X (Y 0x89f89d8dc8db6da8988157d47537126916d044f60e64d40c5055441434824c1100) OW La a3 a3))&&((((X (Y 0x8e289f8998d48937d251149074e4cd70c64b44a6484464022c1280) OX CG a3 a3)&&(X (Y JY) JX Bf a3 a3))&&(X (Y 0x75975571365244f40c34b3ca2c93072863053441433c1100) OY De a3 a3))&&(X (Y Jh) Jg Cy a3 a3)))&&((((X (Y 0x8df89e8dd89c8db89a7d579475371244f40e5455041431024c1480) Pb La a3 a3)&&(a8 a3 cW BL))&&(X (Y Io) In Ih a3 a3))&&(X (Y FL) Pe Ob a3 a3)))&&((((X (Y FL) Pj JA Be Be)&&(X (Y 0x71959334a3c9388407101) NA NA AQ Be))&&(X (Y FL) Mt Ic AQ AQ))&&(X (Y MT) Mo Cy BL zD)))=true:=by decide +kernel
lemma YK:(((((((X (Y FL) Pj JA BL BL)&&(X (Y MT) Mo Cy Bc Bc))&&(X (Y 0x6d864f3cc6893872467432c24410c0) Pj JA JV BL))&&(X (Y 0x6d87113cc60b30a2466453441c30c0) Mt Ic A6 AQ))&&((((X (Y Pv) Pu Nx A6 JV)&&(X (Y FL) Mt Ic a3 a3))&&(X (Y GY) GX GS a3 a3))&&(X (Y 0x6d96577565d56d459365248b5ca2c95484872c64c52441c31424c10c0) Px Bf a3 a3)))&&((((X (Y 0x75c75975565371264f58d5cc2ca5894074464032c1280) Py De a3 a3)&&(X (Y KJ) KI Al a3 a3))&&(X (Y LA) Lz Lw a3 a3))&&(X (Y 0x71a71865759459269140e50d40c60b30a4884872c52822011c0) PB Lw a3 a3)))&&((((a8 a3 dh JV)&&(a8 a3 di A6))&&(X (Y 0x81f8de8dd81b7da7985535515cf48e5cd50c6cb6087476862c52031c2180) PI Hm Ak zI))&&(X (Y 0x7d47884878c25c12c0) BD BD Ak Be)))=true:=by decide +kernel
lemma YL:(((((((X (Y PS) PQ G2 Bc A6)&&(X (Y 0x85f7d78d65d58545937d248b5ca2c95484872c64c52441c31424c10c0) PW Bf JV Be))&&(X (Y 0x55359248f48c30a4c94874c63441c34c1) Gk Cf JV Be))&&(X (Y 0x59559359249040f40d40c4c93464c41c3341) PX Cf JV Be))&&((((X (Y 0x5955d35924914904cf44d40c3494c71c63454c41c3) PY Cf JV Be)&&(X (Y NP) J0 Cy zU Bc))&&(X (Y Qk) FV Cy Ak Be))&&(X (Y 0x89d85c79b6d88575d65957d37527d179064f4cc58a4077062852441c3180) Qo ER Bc AQ)))&&((((X (Y 0x8a081f81e81c89a8996988977965948117ce78d70c68b30a288487645602581280) Qs Qp Ak Be)&&(X (Y Qu) Qt CG Ak Be))&&(X (Y GQ) GP De a3 a3))&&(X (Y 0x8a181e71b6987106cf68e60c54a589488506) Qz Qv a3 a3)))&&((((X (Y 0x7196d871661270f6cd64c34a4c9586603581280) QA De a3 a3)&&(X (Y 0x71b6d86d67147135126cf68d60c34a4c9588587286503281200) QB De a3 a3))&&(a8 Ak cZ QD))&&(a6 QD Bc)))=true:=by decide +kernel
lemma YM:(((((((X (Y QJ) QI QC Ak Ak)&&(X (Y GZ) Ba AI AQ Ak))&&(X (Y QM) QL De AQ Be))&&(X (Y 0x5d65d344d40b34a3c92c7306144141) Ct Cm AQ Be))&&((((X (Y GK) GJ AI AQ Ak)&&(X (Y FD) FC AI AQ Ak))&&(X (Y 0x71b6d87167136106cd34a3c9607306583401280) QR De AQ Be))&&(X (Y PS) PQ G2 Be AQ)))&&((((X (Y CF) Ct Cm Be Be)&&(X (Y PS) PQ G2 AQ Be))&&(X (Y NY) Cy Cy A6 Bc))&&(X (Y 0x8df7de8d45d359188e58d48b30a7c84874c53447824c11c0) QX QU AQ A6)))&&((((X (Y Qk) FV Cy zD Bc)&&(X (Y 0x8e189f8d68948537d25914904cf44e4cd3cc40b30a3092c84872462852844031425810c0) J0 Cy a3 a3))&&(X (Y 0x8a189f8dd89a8597d86966555946935525d150e68d38c5cb50a6893875c47431024410c0) QZ Lw a3 a3))&&(X (Y 0x8a185f8dd89a8597d86576566955946935526917505cf40e44d3cc68b68a5093872c52822411c0) Q8 Lw a3 a3)))=true:=by decide +kernel
lemma YN:(((((((X (Y 0x89f89455385258f7ce58d34c30a4c94884874c63441c34c1) Q9 GS a3 a3)&&(X (Y CF) Ct Cm zD zD))&&(X (Y 0x8e18db85a7d97985d42c86856c3142641600) Rb Kx a3 a3))&&(X (Y QM) QL De a3 a3))&&((((X (Y Gw) Gv zC a3 a3)&&(X (Y 0x71b7547136d25114904cf44e40d3cc38b30a3492c8287246) Rc zC a3 a3))&&(X (Y Rf) Re QN a3 a3))&&(X (Y 0x8a189b85a7d979859440e6846c3102641600) Rg La a3 a3)))&&((((X (Y 0x4cf589407184483301) Cm Cm A6 Be)&&(X (Y 0x8dd85b7d9798) Rq LT a3 a3))&&(X (Y 0x8e28df89e7978d459349088e4cd34c30a7c84873067845c24412c0) FV Cy a3 a3))&&(X (Y CF) Ct Cm a3 a3)))&&((((X (Y 0x8e28a18e081e5955d455149058f44e50c3ca3094083863c5304403380) Rr Qv a3 a3)&&(X (Y 0x85e3cc2460c0) Ru HU a3 a3))&&(X (Y RA) Rz Kx a3 a3))&&(X (Y F7) F6 De a3 a3)))=true:=by decide +kernel
lemma YO:(((((((X (Y 0x85e89d7dc79b8588575d65937d179064f4cc44a3c94073062852441c3180) Qo ER a3 a3)&&(X (Y 0x8a081f89d81c75b7198588176556945937d27116ce58d54c50a6892483872852422011c0) RB Lw a3 a3))&&(X (Y 0x81f7de81659488e80d7cc30a288487782581280) RC CG a3 a3))&&(X (Y QJ) QI QC a3 a3))&&((((X (Y 0x8e081f7de8dd8db8178157d17cf7837425c1440) RH La a3 a3)&&(X (Y 0x8e18a081f89e85d81a8d86978166557d481351269180e38d5cc8cb50a6898083875c47438c24410c0) RL RI a3 a3))&&(X (Y RX) J4 Iu a3 a3))&&(X (Y 0x8e28e185e7d75d459159044f8ce5cd48c58b40a309788487406285284403882581040) RY OM a3 a3)))&&((((X (Y 0x7196d865459355249060e40d3cc54a3c96c8287246) NM K5 Ak Be)&&(X (Y IV) IU zJ Ak zI))&&(X (Y R6) R5 zJ Ak zI))&&(X (Y R8) R7 zJ a3 a3)))&&((((X (Y 0x8a185e89c89a85685471078f58c7897085864033c2300) R9 zJ a3 a3)&&(X (Y 0x8a181e6d070f60e68c54a589488506) Sa Sa zI Ak))&&(X (Y 0x84f80e78c8498087863c3382300) Sf zJ zI zI))&&(X (Y Sh) Sg zJ zI zI)))=true:=by decide +kernel
lemma YP:(((((((X (Y 0x75a7546d36924d150f3ce4483c73865052032021410c0) Si Bp zI Be)&&(X (Y 0x79d7d164c80b387686) HP HP zI Be))&&(X (Y BC) BB Bp a3 a3))&&(X (Y R8) R7 zJ zI zI))&&((((X (Y 0x86085e6d874b6896082460c20c0) St Kf zI Ak)&&(X (Y 0x40d34a388287306101) Su Cx Ak Ak))&&(X (Y 0x8e281e69851275068e60c5ca508486144080) Sx Sv zI Ak))&&(X (Y RA) SF La zI zI)))&&((((X (Y 0x75b75a6d77565955d46d36925514cf54e38b5ca5095474463c43822c1240) SG Bf SH Br)&&(X (Y AV) AR AR SH Br))&&(X (Y 0x5d348b2c7505141200) Bz Bp Ak Be))&&(X (Y 0x6d87576d46936125115cf48e4cc38b3c92484473063c5382301240) SJ Bv SH Br)))&&((((X (Y KF) KE CG SH CH)&&(X (Y Hz) SR AI SH CH))&&(X (Y DK) Nf CG SH CH))&&(X (Y OD) OC CG SH CH)))=true:=by decide +kernel
lemma YQ:(((((((X (Y 0x71569465340f2893c4103382341) SS Dm BL zD)&&(a6 SH BL))&&(X (Y 0x71a69965771669461244d2c7141) CE HL CH SH))&&(a6 SY Be))&&((((X (Y Hl) Hk zJ SZ SY)&&(X (Y Hh) Hg CG SZ Gc))&&(X (Y Hj) Hi DF SZ Gc))&&(a6 SZ zI)))&&((((X (Y S3) S2 AR SY NR)&&(X (Y 0x75b7175546cb50a6896c82455446c30c2) Fx Ar SY y3))&&(X (Y 0x44f44d3cc2c72461852841c32021410c0) CO yZ SY y3))&&(a6 SY zI)))&&((((X (Y 0x75b75844f44c2462452842c32022c0) C5 Dd y3 SY)&&(X (Y Qu) Qt CG S5 CH))&&(X (Y 0x89f7de7da8197d88948137d278e70d68c30a288487642601280) S6 CG S5 CH))&&(X (Y 0x86089f81b6da8598948538127ce70d6cc30a689248487686642281240) S7 CG S5 CH)))=true:=by decide +kernel
lemma YR:(((((((a6 S5 Bc)&&(X (Y QJ) QI QC S5 S5))&&(X (Y Hz) SR AI S9 AJ))&&(X (Y Tb) Ta AI Bc zD))&&((((X (Y DK) DJ zC BL zD)&&(X (Y 0x89f7dc7d97988947d379270e64d60c30a288487) Tc zC Bc zD))&&(X (Y 0x89f7dc7da8198948137d270e68d64c30a4884872822011c0) Td AW BL Bc))&&(a6 S9 Bc)))&&((((a6 S9 BL)&&(X (Y 0x85e6d83cc246) Ti Os S9 S9))&&(X (Y 0x5d55d355255154f48d58c40b30a5894472863042c3181) Gp Gl FW CN))&&(X (Y QM) QL De A6 Bc)))&&((((X (Y 0x75c71871675471349149060e5cd40c588447406) Tj zC A6 zD)&&(a6 FW A6))&&(X (Y Rf) Re QN AJ FW))&&(X (Y 0x6587175d36d144d64b2c76054c43431c0) M4 Ct Tm AS)))=true:=by decide +kernel
lemma YS:(((((((X (Y Ox) Ow Hm Be zI)&&(X (Y RX) J4 Iu Tp SY))&&(X (Y Tr) Tq Bp Be Be))&&(X (Y KV) KS KS LF NR))&&((((X (Y Tv) Tu Hm FZ SZ)&&(X (Y 0x8e28e081f81e89d7dc79a6998186577d67d471188e58d78c60b78a788487685802501200) PJ Tw Gc FZ))&&(X (Y 0x75c71b75a5d65956d25115d040f5ce68c5cb4492c87465c54442c2740) DQ ED Tz SH))&&(X (Y 0x6546084877425c12c0) KS KS Am NR)))&&((((X (Y BQ) Ap Al Ak zI)&&(X (Y OI) OH HU Ak Be))&&(X (Y 0x8e28a089f8dd75c7987d76965d45d275170e68d60c78b30a2885c7585502481280) TD HU Ak Be))&&(X (Y 0x59349040e408387306504101200) JF Bp Ak Be)))&&((((X (Y EQ) EP DF Ak zI)&&(X (Y 0x5945534904cf40e3cd50c2061841c3200) G1 zC a3 a3))&&(X (Y RX) J4 Iu Ak Be))&&(X (Y TW) TV DX AQ Be)))=true:=by decide +kernel
lemma YT:(((((((X (Y C0) Bk Bk Ak AQ)&&(X (Y 0x7597577555d46536924d164f48e54d5cc509447386) T1 Cf BL Be))&&(X (Y Tr) Tq Bp a3 a3))&&(X (Y EE) ED DL Be BL))&&((((X (Y EE) ED DL zI Ak)&&(X (Y S3) S2 AR a3 a3))&&(X (Y AO) AM AI a3 a3))&&(X (Y Me) Md Bf a3 a3)))&&((((X (Y 0x71a6d87175d66d46d369060f58e50c68b6095875064053c3381300) T5 DX a3 a3)&&(X (Y TW) TV DX a3 a3))&&(X (Y CF) CP MB a3 a3))&&(X (Y CM) CK CG a3 a3)))&&((((X (Y BQ) Ap Al a3 a3)&&(X (Y KF) KE CG a3 a3))&&(X (Y 0x75a7195d45933ce3cd38b34a3c93066856446c3142101600) T9 La a3 a3))&&(X (Y DR) DQ DL a3 a3)))=true:=by decide +kernel
lemma YU:(((((((X (Y Sh) Sg zJ a3 a3)&&(X (Y Jj) Ji zJ a3 a3))&&(X (Y 0x71a71469361240e408387306101) C1 Bp a3 a3))&&(X (Y 0x8e289d89c8ce88d80c748707686185304102141100) Ug Cx a3 a3))&&((((X (Y 0x7176d569361255048f48e54c40b54a5c94883c74c6385303281200) Um DX a3 a3)&&(X (Y R6) R5 zJ a3 a3))&&(X (Y 0x8a181e5955126d070f60e68c58a549508486) Ur Un a3 a3))&&(X (Y R8) Ut Lj a3 a3)))&&((((X (Y 0x89e79c89b7168156d078f60e68c54a709488506583402280) Uu Lj a3 a3)&&(X (Y 0x89d85c71b7988575d679171070b44a3c9306585403280) Uv LQ a3 a3))&&(X (Y 0x8a186089d81c71b85881771669559471269155048f48e58c50b54a5c9488406385283200) Uw LQ a3 a3))&&(X (Y 0x89e8975d28915d08ce88d44c40b7885c75865844824412c0) y5 yZ a3 a3)))&&((((X (Y 0x8e289d8dc8da89885575471245054f48b50a5494484063c32c2280) Uz zJ a3 a3)&&(X (Y Io) UE NV a3 a3))&&(X (Y 0x75b6da7546d36925114cf48e38b2c92484473c63822c1240) UF Bp a3 a3))&&(X (Y 0x8e185e7977958528ce84d78c54b3495c85472c64822c1240) UG Cx a3 a3)))=true:=by decide +kernel
lemma YV:(((((((X (Y UK) Mf Mj Be JV)&&(X (Y DU) DT Cx a3 a3))&&(X (Y 0x81e79c81a81888e80d78c34a708707606682601280) UL Cx a3 a3))&&(X (Y 0x8e289e7977968928ce88d78c58b34a5c85872c64822c1280) UM Cx a3 a3))&&((((X (Y 0x5d55d45d35124d148f50e48d449308507505383202081080) UV Dm Av zD)&&(X (Y Hr) Hq Hm zU Av))&&(X (Y IT) IS Ar zU zI))&&(X (Y UX) UW zC a3 a3)))&&((((X (Y IP) IN Hm zU JV)&&(X (Y 0x8df89e8d48937d278e48d48b30a4c84874c53441024c11c0) UZ CG a3 a3))&&(a8 zU cP Nl))&&(X (Y 0x8a089f89689580f7ce58d2893c4103382341) U2 Dm zD zD)))&&((((X (Y 0x8e27dc7198978d68d58947cf74e70d5cb64a6495c85832c2281) U3 Dm zD zD)&&(X (Y 0x89d80b68a7c56441c2) IC IC Bc zU))&&(X (Y 0x89c81a7d98958147d370f68e64d2893c4103382341) U4 Dm a3 a3))&&(X (Y IB) IA Dm a3 a3)))=true:=by decide +kernel
lemma YW:(((((((X (Y Ox) Ow Hm Kd Ak)&&(X (Y Tv) Tu Hm Kd Ak))&&(X (Y BJ) BH BD a3 a3))&&(a8 Kd b9 Vb))&&((((a6 Vb zU)&&(a8 Kd cP Ve))&&(a6 Ve Be))&&(X (Y HB) HA Hv Kd Kd)))&&((((X (Y Hr) Hq Hm Kd Ak)&&(X (Y Tb) Ta AI Kd zI))&&(X (Y HT) HS Bf a3 a3))&&(X (Y Vk) Vj Iq Kd Kd)))&&((((X (Y Io) Vl Iq Kd Kd)&&(X (Y C3) Vm Bb a3 a3))&&(X (Y GK) GJ AI BL zI))&&(X (Y FD) FC AI BL zI)))=true:=by decide +kernel
lemma YX:(((((((a8 BL b9 Vo)&&(X (Y PS) PQ G2 Kd BL))&&(X (Y 0x7197587575d675559459365171060e68d50c70b68a649607506445404383341300) Vt ML a3 a3))&&(X (Y 0x8e28a17975d67957d459259149058f84e54d40c48b4093084474451442c38c25c12c0) VC Rv a3 a3))&&((((X (Y VL) J9 Hv Kd Kd)&&(X (Y Oz) Aq zT zU zU))&&(X (Y 0x75a7597555d465369264f5cd50c2461851c2241) VM Cf zU Be))&&(X (Y 0x5d42c86856c3742641600) KK KK BL zU)))&&((((X (Y DR) DQ DL BL zI)&&(X (Y GZ) Ba AI BL zI))&&(X (Y 0x71a71469361240d34a388287306) VQ zC BL zD))&&(X (Y VL) J9 Hv BL zD)))&&((((X (Y CF) CP MB zD zD)&&(X (Y CF) CP MB Be Be))&&(X (Y 0x6957136d249054e68a5484073c65042033810c0) VV Bf zD A6))&&(X (Y 0x59559340f40d3ca3493882872441c3202101) VW Dm zD zD)))=true:=by decide +kernel
lemma YY:(((((((X (Y 0x5d559344f40d3cb34a2c93882873c5344143382101) VX Dm zD zD)&&(X (Y 0x5545d351255148d44c449308507505383201200) UV Dm zD Bc))&&(X (Y 0x75a7547536d268e5cd54c3054821410c0) DS AW zD Bc))&&(X (Y 0x59340d34a3c9388287306101) V7 Dq zD zD))&&((((X (Y CF) DB Dq zD zD)&&(X (Y EE) ED DL zD AQ))&&(X (Y BQ) Ap Al zD AQ))&&(X (Y 0x75b6d86176156d274e6cd60c54b3495c85472c64822c1240) V8 Cx zD Ak)))&&((((X (Y 0x5d455348e4cd50c48b4c92075061851c3200) V9 zC a3 a3)&&(X (Y AO) AM AI zD zD))&&(X (Y CF) Wc Mz zD zD))&&(X (Y KJ) KI Al Bc AQ)))&&((((X (Y UK) Mf Mj zD Bc)&&(a8 zD b9 Wd))&&(a6 Wd zD))&&(a8 zD cP We)))=true:=by decide +kernel
lemma YZ:(((((((a6 We Be)&&(X (Y FL) Dd C5 zU zU))&&(X (Y NU) M4 Cm Bc Be))&&(X (Y Wk) TS TS A6 Bc))&&((((X (Y Wk) TS TS AQ Be)&&(X (Y Vk) Wr Ic AQ AQ))&&(X (Y Vk) Wr Ic a3 a3))&&(X (Y Pv) Pu Nx a3 a3)))&&((((a8 a3 dj Av)&&(X (Y 0x5535124cf50e4cd50c489308207383202501080) Wx Dm Bc zD))&&(X (Y UX) UW zC AQ zD))&&(X (Y 0x6da7546d36924d14cf64c3cb5093874463c22c1240) Wz CG a3 a3)))&&((((X (Y DK) Nf CG a3 a3)&&(X (Y FL) Pj JA a3 a3))&&(X (Y L3) L2 LZ a3 a3))&&(h7 zO 11 14 zA)))=true:=by decide +kernel
lemma ZA:(((((((h7 AE 11 14 Aj)&&(h7 Bk 10 14 AN))&&(h7 Bk 10 14 AS))&&(h7 B7 11 14 NR))&&((((h7 CP 11 14 CL)&&(h7 EV 12 14 Av))&&(h7 zO 11 14 E9))&&(h7 C5 10 14 Fy)))&&((((h7 FV 10 14 FW)&&(h7 ER 10 14 F4))&&(h7 zO 11 14 A7))&&(h7 GE 11 14 Gz)))&&((((h7 G2 11 14 A6)&&(h7 In 12 14 Kc))&&(h7 KP 12 14 LG))&&(h7 Ml 11 14 Mk)))=true:=by decide +kernel
lemma ZB:(((((((h7 Mo 10 14 J8)&&(h7 Mt 10 14 Mq))&&(a6 NQ JV))&&(a6 WM zI))&&((((h7 SP 11 14 SH)&&(h7 OM 11 14 CH))&&(h7 Hm 10 14 SZ))&&(h7 B7 11 14 SY)))&&((((h7 C5 10 14 y3)&&(h7 KP 12 14 zI))&&(h7 QI 11 14 S5))&&(h7 Ti 11 14 S9)))&&((((h7 Re 10 14 AJ)&&(h7 M4 10 14 Tm))&&(h7 B7 11 14 FZ))&&(h7 PQ 11 14 CN)))=true:=by decide +kernel
lemma ZC:(((((h7 PQ 11 14 Bc)&&(h7 J4 11 14 Tp))&&(((h7 KS 10 14 LF)&&(h7 PJ 11 14 Gc))&&(h7 TA 11 14 Tz)))&&((h7 B7 11 14 Br)&&(h7 KS 10 14 Am)))&&(((h7 EV 12 14 zD)&&(h7 G2 11 14 AQ))&&(h7 B7 11 14 Be)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZD:(((((((a5 yX 13394 65665 yY 0 0 5 [] dk a3)&&(a5 yZ 13394 82309 y4 16 18 8 [] [(yX,6)] y3))&&(a5 zC zE zF zG 0 0 6 [] dk zD))&&(a5 zJ zK zL zM 16 16 7 [] [(zH,7)] y3))&&((((a5 zO zP zQ zR 16912 20050 11 [] zS zA)&&(a5 zT zV zW yY 0 0 5 [] dk zU))&&(a5 zX zY zZ Ai 16 18 8 [] [(zT,6)] y3))&&(a5 Al An Ao zM 16 18 8 [] [(zT,6)] Am)))&&((((a5 Ar As At y4 16 18 8 [] [(Aq,6)] y3)&&(a5 zJ zK zL zM 16 16 7 [] [(zH,7)] zI))&&(a5 Ax Ay Az AA AC AD 10 [] AB Aj))&&(a5 AE AF AG AH 16 16 11 [] [(Ax,11)] Aj)))&&((((a5 AI AK AL zM 16 17 8 [] [(zC,7)] AJ)&&(a5 AR AT AU y4 16 17 8 [] [(AP,7)] AS))&&(a5 AW AX AY zG 0 0 5 [] dk AQ))&&(a5 AI AK AL zM 16 18 8 [] [(AZ,6)] A7)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZE:(((((((a5 Bb 45634 137 yY 0 0 5 [] dk Bc)&&(a5 Bf Bg Bh zM 16 18 8 [] [(Bd,6)] A7))&&(a5 Bk Bl Bm AA AC Bo 10 [] Bn AN))&&(a5 Bp Bq Bh zG 0 0 6 [] dk Be))&&((((a5 Bf Bg Bh zM 16 17 8 [] [(Bp,7)] Br)&&(a5 AR AT AU y4 16 17 8 [] [(Bs,7)] Br))&&(a5 Bk Bl Bm AA AC Bo 10 [] Bu AS))&&(a5 Bv Bw Bx y4 16 16 7 [] [(Bp,7)] Ak)))&&((((a5 BD BE BF AA 16912 19025 9 [] BG Be)&&(a5 Al An Ao zM 528 561 8 [] BP BL))&&(a5 Al An Ao zM 16912 18993 8 [] BR zI))&&(a5 BW BX BY zM 16 16 7 [] [(BK,7)] zI)))&&((((a5 B7 B8 B9 zR Cb Cc 11 [] Ca Be)&&(a5 Cf Cg Ch Ci 0 0 5 [] dk Be))&&(a5 Cm Cn Co Cp Cr Cs 9 [] Cq Be))&&(a5 AW AX AY zG 0 0 5 [] dk Bc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZF:((((((a5 Bf Bg Bh zM 16 17 7 [] [(Cu,6)] A6)&&(a5 Cx 12354 16773 zG 0 0 5 [] dk Ak))&&(a5 zC zE zF zG 0 0 5 [] dk a3))&&((((a5 Bp Bq Bh zG 0 0 5 [] dk a3)&&(a5 Cy Cz CA AA CC CD 9 [] CB Bc))&&(a5 CG CI CJ y4 16 17 8 [] [(zC,7)] CH))&&(a5 yZ 13394 82309 y4 16 18 8 [] [(Cx,6)] CN)))&&((((a5 CP CQ CR CS AC CU 11 [] CT CL)&&(a5 AR AT AU y4 16912 17969 7 [] CX a3))&&(a5 Bk Bl Bm AA 16912 20049 9 [] CZ Be))&&(a5 C5 C6 C7 C8 Cr Db 9 [] Da Ak)))&&((((a5 De Df Dh Ai 16 16 7 [] [(Cd,7)] Bc)&&(a5 Dm Dn 16780 zM 16 17 7 [] [(Dk,6)] zD))&&(a5 Dq Dr Ds AA Du DA 9 [] Dt zD))&&(a5 DF DG DH zM 16 16 6 [] [(zC,6)] AQ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZG:(((((a5 DL DM DN AA CC DP 9 [] DO AQ)&&(a5 Ax Ay Az AA CC DW 9 [] DV zI))&&(((a5 DX DY DZ zM 16 16 6 [] [(Cd,6)] a3)&&(a5 DL DM DN AA 528 560 8 [] EC a3))&&(a5 Bf Bg Bh zM 16 16 6 [] [(Bp,6)] a3)))&&((a5 EJ EK EL EM 528 560 8 [] EN a3)&&(a5 ER ES ET AA 16 17 8 [] [(EP,7)] zD)))&&(((a5 EV EW EX EY E7 E8 12 [] EZ Av)&&(a5 Ar As At y4 16 18 8 [] [(DS,6)] CH))&&(a5 AI AK AL zM 16912 18993 8 [] FB zD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZH:(((((((a5 Dd FH FI C8 AC FK 10 [] FJ Fy)&&(a5 FN 46674 65673 Ai 16 18 8 [] [(FM,6)] A7))&&(a5 CE FR FT AA AC Bo 10 [] FU AS))&&(a5 FY F0 F1 y4 528 561 8 [] F2 FZ))&&((((a5 De Df Dh Ai 528 593 8 [] F5 FZ)&&(a5 DF DG DH zM 528 561 8 [] Gd Gc))&&(a5 ER ES ET AA Cr Gi 10 [] Gh F4))&&(a5 Gl Gm 65672 Gn 16 18 8 [] [(Gk,6)] CN)))&&((((a5 Ct zP Gr Cp Du Gu 10 [] Gs AS)&&(a5 zO zP zQ zR 16 16 11 [] [(Ct,11)] AS))&&(a5 DF DG DH zM 16 16 7 [] [(zC,7)] Ak))&&(a5 De Df Dh Ai 16 16 7 [] [(Cd,7)] Be)))&&((((a5 ER ES ET AA AC AD 9 [] Gx AQ)&&(a5 GE GF GG zR AC GI 11 [] GH Gz))&&(a5 GM GN GO AA 16 16 9 [] [(GJ,9)] A6))&&(a5 Gl Gm 65672 Gn 16 16 6 [] [(Gk,6)] Bc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZI:(((((a5 GS GT AL GU AC GW 9 [] GV zD)&&(a5 G2 Hb Hc CS 16 17 11 [] [(GM,10)] Ha))&&((a5 G2 Hb Hc CS He Hf 11 [cY] Hd A6)&&(a5 CG CI CJ y4 16 16 7 [] [(Bp,7)] Ak)))&&((a5 Bf Bg Bh zM 16 16 7 [] [(Bp,7)] Be)&&(a5 Hm Hn Ho C8 Cr Gi 9 [] Hp zI)))&&(((a5 AI AK AL zM 528 561 8 [] Hs Ak)&&(a5 Hv Hw Hx C8 16 16 9 [] [(Ht,9)] Be))&&(a5 HF HG HH AA 528 560 9 [] HI Be)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZJ:((((a5 Cy Cz CA AA AC HK 9 [] HJ Be)&&((a5 C5 C6 C7 C8 16912 20081 9 [] HM zU)&&(a5 CG CI CJ y4 16 16 7 [] [(Bp,7)] Be)))&&((a5 HP HQ HR AA 16 16 8 [] [(HN,8)] Be)&&(a5 Bf Bg Bh zM 16 16 7 [] [(Bp,7)] Ak)))&&((a5 HU HV HW AA 16 16 8 [] [(HS,8)] Be)&&(a5 Ic Id Ie EM Cr Ig 8 [] If a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZK:((((((a5 Ih Ii Ij Ik E7 Im 12 [] Il Be)&&(a5 Ic Id Ie EM 16 16 9 [] [(Ip,9)] AQ))&&(a5 Iq Ir Is zR 528 528 10 [] It A6))&&(((a5 HF HG HH AA 16 16 9 [] [(HC,9)] Bc)&&(a5 Hv Hw Hx C8 16 16 9 [] [(AI,9)] zD))&&(a5 Iu Iv Iw AH 528 528 10 [] Ix Bc)))&&(((a5 IC ID IE C8 16 16 8 [] [(IA,8)] zU)&&(a5 zJ zK zL zM 16 16 6 [] [(zH,6)] a3))&&(a5 II IJ IK AH AC IM 10 [] IL A6)))&&(((a5 Hm Hn Ho C8 16 16 8 [] [(EH,8)] zD)&&(a5 Ar As At y4 16 17 7 [] [(IQ,6)] zD))&&(a5 IW IX IY IZ 16 16 7 [] [(IU,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZL:((((a5 Jb Jc Jd zR Du Jf 10 [] Je A6)&&(a5 Jk Jl Jm Jn 528 560 9 [] Jo A6))&&(a5 Jp Jq Jr EM 16 16 8 [] [(Ji,8)] A6))&&((a5 Ih Ii Ij Ik 16 17 12 [] [(Iq,11)] Ha)&&(a5 Ih Ii Ij Ik 16 17 12 [cY] [(Iy,11)] Jt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZM:(a5 Ih Ii Ij Ik Jv Jw 12 [cZ,cY] Ju A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZN:(((((((a5 JA JB JC C8 16912 17968 9 [] JD BL)&&(a5 JH JI JJ Ai 16 16 7 [] [(JF,7)] AQ))&&(a5 JM JN JO EM 16912 18992 9 [] JP Ak))&&(a5 JQ JR JS zR 528 528 10 [] JT Ak))&&((((a5 AI AK AL zM 16 17 8 [] [(zC,7)] Br)&&(a5 FN 46674 65673 Ai 16 18 8 [] [(Bb,6)] CN))&&(a5 J0 J1 J2 AA AC Bo 10 [] J3 A7))&&(a5 J4 J5 J6 AH 16 16 11 [] [(FV,11)] A7)))&&((((a5 AI AK AL zM 16 17 7 [] [(zC,6)] zI)&&(a5 Hv Hw Hx C8 16 16 8 [] [(Ht,8)] Kd))&&(a5 Kf zV Kg Gn 16 16 6 [] [(zT,6)] Ak))&&(a5 Kh Ki Kj EM 16 17 8 [] [(Kf,7)] Ak)))&&((((a5 In Ko Kp Ik 16 17 12 [di,cP] [(JU,11)] Kn)&&(a5 In Ko Kp Ik 16 16 12 [b9,di,cP] [(J7,12)] Kq))&&(a5 In Ko Kp Ik Cr Ks 12 [cU,b9,di,cP] Kr Kc))&&(a5 FY F0 F1 y4 16 16 7 [] [(Cd,7)] Be)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZO:(((((((a5 zJ zK zL zM 16 16 7 [] [(zH,7)] Be)&&(a5 DX DY DZ zM 16 16 7 [] [(Cd,7)] Be))&&(a5 Kx Ky Kz C8 Du KB 9 [] KA Be))&&(a5 Ax Ay Az AA AC KH 9 [] KG Be))&&((((a5 KK KL KM AH Jv KO 11 [] KN Be)&&(a5 KP KQ KR EY 16 16 12 [] [(KK,12)] Be))&&(a5 KS KT KU C8 16 16 9 [] [(BS,9)] Be))&&(a5 DL DM DN AA AC Bo 9 [] KW Ak)))&&((((a5 KX KY KZ zR 528 528 10 [] K0 Ak)&&(a5 JA JB JC C8 16 16 9 [] [(BS,9)] Be))&&(a5 DL DM DN AA AC K2 9 [] K1 zI))&&(a5 KX KY KZ zR 528 528 10 [] K3 zI)))&&((((a5 K5 K6 K7 EM Cr K9 9 [] K8 Be)&&(a5 La Lb Lc AA 16 16 8 [] [(Hk,8)] zI))&&(a5 Lf Lg Lh zM 16 16 6 [] [(Ld,6)] a3))&&(a5 Kx Ky Kz C8 Cr Ig 8 [] Li a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZP:(((((((a5 Lj Lk Ll Jn 16 16 8 [] [(zJ,8)] zI)&&(a5 Lm Ln Lo zR AC KH 10 [] Lp zI))&&(a5 Lr Ls Lu Jn 528 560 9 [] Lv zI))&&(a5 Lw Lx Ly EM 16 16 8 [] [(Jy,8)] BL))&&((((a5 KP KQ KR EY 16 17 12 [] [(KX,11)] LB)&&(a5 KP KQ KR EY 16 17 12 [cY] [(KX,11)] LC))&&(a5 KP KQ KR EY Cb LE 12 [cZ,cY] LD zI))&&(a5 Lm Ln Lo zR 16 16 10 [] [(K5,10)] BL)))&&((((a5 Al An Ao zM 16 17 8 [] [(BN,7)] LF)&&(a5 CG CI CJ y4 16 16 6 [] [(zC,6)] a3))&&(a5 Lw Lx Ly EM 16 16 7 [] [(Hg,7)] a3))&&(a5 LL LM LN AA 16 16 7 [] [(LK,7)] a3)))&&((((a5 LO LP DZ Cp 16 16 7 [] [(DX,7)] a3)&&(a5 LQ LR LS Jn 16 16 7 [] [(Au,7)] a3))&&(a5 LT LU LV CS Du LX 9 [] LW a3))&&(a5 LZ L0 L1 Cp 16 16 8 [] [(LY,8)] Be)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZQ:(((((((a5 KP KQ KR EY 16 17 12 [dg,cP] [(Lm,11)] L6)&&(a5 KP KQ KR EY 16 17 12 [b9,dg,cP] [(Lm,11)] L9))&&(a5 KP KQ KR EY Cr Mb 12 [cU,b9,dg,cP] Ma LG))&&(a5 Mf Mg Mh AA 16912 17969 10 [] Mi A7))&&((((a5 Ml Mm Mn CS 16 16 11 [] [(Mj,11)] Mk)&&(a5 Mt Mu Mv EM AC Bo 10 [] Mw Mq))&&(a5 Cy Cz CA AA Cr Ig 8 [] Mx a3))&&(a5 Dq Dr Ds AA 16 16 7 [] [(CG,7)] a3)))&&((((a5 De Df Dh Ai 16 16 6 [] [(Cd,6)] a3)&&(a5 Cm Cn Co Cp 16 16 7 [] [(De,7)] a3))&&(a5 yZ 13394 82309 y4 16 16 6 [] [(yX,6)] a3))&&(a5 Mz MA 82316 EM 16 16 7 [] [(My,7)] a3)))&&((((a5 MB MC MD CS AC KH 9 [] ME a3)&&(a5 La Lb Lc AA 16 16 7 [] [(Hk,7)] a3))&&(a5 LZ L0 L1 Cp 16 16 7 [] [(Ku,7)] a3))&&(a5 MH MI Lh Jn 16 16 7 [] [(Lf,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZR:((((((a5 ML MM DZ GU 528 528 7 [] MN a3)&&(a5 MP MQ Kz CS Du LX 9 [] MR a3))&&(a5 MV MW MX MY Jv M0 11 [] MZ zU))&&(((a5 Lm Ln Lo zR AC M2 10 [] M1 Ak)&&(a5 MV MW MX MY 16 16 11 [] [(Lm,11)] Ak))&&(a5 MB MC MD CS 528 528 10 [] M3 Be)))&&(((a5 Dq Dr Ds AA 16 16 8 [] [(De,8)] Be)&&(a5 M6 Na Nb EM 16 16 8 [] [(Bf,8)] Be))&&(a5 Nc Nd F1 EM 16 16 8 [] [(MJ,8)] Be)))&&((((a5 La Lb Lc AA 16 16 8 [] [(Hk,8)] AQ)&&(a5 Nh Ni Nj C8 528 528 8 [] Nk Be))&&(a5 MV MW MX MY 16 17 12 [] [(MB,11)] Nl))&&(a5 MV MW MX MY 16 17 12 [b9] [(MB,11)] Nm)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZS:((((((a5 MV MW MX MY No Np 12 [cU,b9] Nn Be)&&(a5 MB MC MD CS 16 16 10 [] [(Dq,10)] Bc))&&(a5 Nq Nr Ns zR 16 16 10 [] [(HL,10)] Bc))&&(((a5 MV MW MX MY 528 528 11 [] Nt Bc)&&(a5 MV MW MX MY 16 16 11 [] [(Lm,11)] zI))&&(a5 Cy Cz CA AA 16 16 9 [] [(AI,9)] zD)))&&(((a5 MB MC MD CS 528 528 10 [] Nu zD)&&(a5 MV MW MX MY 16 16 11 [] [(MB,11)] zD))&&(a5 AI AK AL zM 16 16 6 [] [(zC,6)] a3)))&&(((a5 Nx Ny Nz Cp 16 16 7 [] [(Nv,7)] a3)&&(a5 NA NB NC ND AC KH 9 [] NE a3))&&(a5 K5 K6 K7 EM CC NL 8 [] NK a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZT:(((((((a5 MV MW MX MY E7 NO 11 [cV,dg,cU,cZ,cP,cY,b9] NN a3)&&(a5 AR AT AU y4 16 17 8 [] [(CV,7)] NR))&&(a5 Nx Ny Nz Cp 528 560 9 [] NT JV))&&(a5 Cm Cn Co Cp 16 17 8 [] [(GR,7)] zD))&&((((a5 Iq Ir Is zR 16 16 10 [] [(Jg,10)] zU)&&(a5 NV C6 NW CS 16 16 10 [] [(C5,10)] zU))&&(a5 Ih Ii Ij Ik 528 528 11 [] NX zU))&&(a5 Iu Iv Iw AH 16 16 10 [] [(Cy,10)] AQ)))&&((((a5 Iq Ir Is zR 16 16 10 [] [(Ic,10)] AQ)&&(a5 Ih Ii Ij Ik 528 528 11 [] NZ AQ))&&(a5 Iu Iv Iw AH 16 16 10 [] [(Cy,10)] zD))&&(a5 JQ JR JS zR 16 16 10 [] [(JA,10)] BL)))&&((((a5 Ih Ii Ij Ik 528 528 11 [] Oa BL)&&(a5 Ih Ii Ij Ik 16 16 11 [] [(JQ,11)] Ak))&&(a5 Ob Oc Od zR 16 16 10 [] [(JA,10)] Ak))&&(a5 Of Og Oh IZ 16912 17968 8 [] Oi a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZU:((((((a5 Al An Ao zM 16 16 6 [] [(BK,6)] a3)&&(a5 Dm Dn 16780 zM 16 16 6 [] [(Dk,6)] Bc))&&(a5 Ob Oc Od zR Du Om 10 [] Ol zU))&&(((a5 Ob Oc Od zR 16 16 10 [] [(HL,10)] Bc)&&(a5 Ob Oc Od zR 528 528 10 [] On Be))&&(a5 Ob Oc Od zR He Oq 10 [cP,cZ,b9,cY] Op a3)))&&(((a5 Hv Hw Hx C8 16 16 7 [] [(AI,7)] a3)&&(a5 Os Ot Ou zR AC AD 9 [] Ov a3))&&(a5 HF HG HH AA 16 16 7 [] [(yZ,7)] a3)))&&((((a5 Hm Hn Ho C8 16 16 7 [] [(Hg,7)] a3)&&(a5 Iu Iv Iw AH AC KH 9 [] Oy a3))&&(a5 zT zV zW yY 0 0 4 [] dk a3))&&(a5 Ar As At y4 16 16 5 [] [(Aq,5)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZV:((((((a5 Kh Ki Kj EM 16 17 7 [] [(IS,6)] a3)&&(a5 Jk Jl Jm Jn 16 16 7 [] [(OA,7)] a3))&&(a5 NV C6 NW CS Cb OF 9 [] OE a3))&&(((a5 HU HV HW AA 16 17 7 [] [(OG,6)] a3)&&(a5 Cx 12354 16773 zG 0 0 4 [] dk a3))&&(a5 OM FR ON zR Cb OP 9 [] OO a3)))&&(((a5 JM JN JO EM 16 16 7 [] [(BS,7)] a3)&&(a5 Dm Dn 16780 zM 16 16 5 [] [(OR,5)] a3))&&(a5 IC ID IE C8 16 17 7 [] [(Oj,6)] a3)))&&(((a5 Lr Ls Lu Jn 16 16 7 [] [(Lq,7)] a3)&&(a5 Jb Jc Jd zR Cb OV 9 [] OU a3))&&(a5 II IJ IK AH CC Pa 9 [] OZ a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZW:(((((((a5 Ih Ii Ij Ik E7 Pd 11 [cY,cW,cU,cP,b9] Pc a3)&&(a5 Pf Pg Ph Pi 16 16 11 [] [(Pe,11)] zU))&&(a5 NA NB NC ND 16 16 10 [] [(Mo,10)] Be))&&(a5 Ml Mm Mn CS 16 16 10 [] [(Pj,10)] Be))&&((((a5 Pf Pg Ph Pi 528 528 11 [] Pk Be)&&(a5 Pl Pm Mv Pn 16 16 10 [] [(Mt,10)] AQ))&&(a5 Pf Pg Ph Pi 528 528 11 [] Po AQ))&&(a5 NA NB NC ND 16 16 10 [] [(Mo,10)] BL)))&&((((a5 Ml Mm Mn CS 16 16 10 [] [(Pj,10)] BL)&&(a5 Pf Pg Ph Pi 528 528 11 [] Pk BL))&&(a5 NA NB NC ND Cr Pq 10 [] Pp Bc))&&(a5 Pf Pg Ph Pi 16 16 11 [] [(NA,11)] Bc)))&&((((a5 Ml Mm Mn CS 16 16 10 [] [(Lr,10)] zI)&&(a5 Pf Pg Ph Pi 16 16 11 [] [(Ml,11)] zI))&&(a5 Mj Pr Ps AA 16 16 9 [] [(KI,9)] JV))&&(a5 Ml Mm Mn CS 528 528 10 [] Pt JV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZX:(((((((a5 Pf Pg Ph Pi 16 16 11 [] [(Ml,11)] JV)&&(a5 Pl Pm Mv Pn 528 528 10 [] Pw A6))&&(a5 Pf Pg Ph Pi 16 16 11 [] [(Pl,11)] A6))&&(a5 GS GT AL GU 16 16 7 [] [(AI,7)] a3))&&((((a5 Pl Pm Mv Pn AC PA 9 [] Pz a3)&&(a5 Mj Pr Ps AA 16 16 7 [] [(KI,7)] a3))&&(a5 Pf Pg Ph Pi Jv PD 11 [di,dh,dg,cZ,cW,cU,cP,b9] PC a3))&&(a5 PE PF Kp PG 528 528 12 [] PH a3)))&&((((a5 PJ PK PL AH 528 528 10 [] PM Ak)&&(a5 PN PO PP Ik 16 16 11 [] [(PJ,11)] Ak))&&(a5 PT PU PV Ik 16 16 12 [] [(PQ,12)] Bc))&&(a5 PZ Qa J2 ND Cr Qc 10 [] Qb JV)))&&((((a5 Qd Qe Qf EY 16 16 11 [] [(PZ,11)] JV)&&(a5 PZ Qa J2 ND 16 16 10 [] [(J0,10)] zU))&&(a5 Qg Qh Qi MY 528 560 11 [] Qj zU))&&(a5 Ql Qm Qn CS 16 16 10 [] [(FV,10)] Ak)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZY:((((((a5 Qp Qq Qr AA 16 16 8 [] [(CG,8)] Be)&&(a5 Qv Qw Qx C8 528 528 7 [] Qy a3))&&(a5 QC QE QF zR 16 16 10 [] [(Qo,10)] QD))&&(((a5 QC QE QF zR Du QH 10 [cZ] QG Ak)&&(a5 Qg Qh Qi MY 528 528 11 [] QK Ak))&&(a5 QN QO QP EM 16912 18992 9 [] QQ AQ)))&&(((a5 G2 Hb Hc CS Cb QT 11 [] QS AQ)&&(a5 Qg Qh Qi MY 16 15 11 [] [(PQ,12)] Be))&&(a5 Qg Qh Qi MY 16 16 12 [] [(PQ,12)] Bc)))&&((((a5 G2 Hb Hc CS 16 16 10 [] [(Ct,10)] Be)&&(a5 QU QV QW CS 16 16 10 [] [(Cy,10)] A6))&&(a5 Qg Qh Qi MY 528 528 11 [] QY AQ))&&(a5 Qg Qh Qi MY 16 16 11 [] [(PZ,11)] JV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZZ:(((((a5 PZ Qa J2 ND AC KH 9 [] Ra a3)&&(a5 QN QO QP EM AC GI 8 [] Rd a3))&&(((a5 Qg Qh Qi MY Du Ri 11 [] Rh zD)&&(a5 Rj Rk Rl Pn 16 16 10 [] [(Cm,10)] A6))&&(a5 Rm Rn Ro zR 16 16 10 [] [(Jg,10)] A6)))&&((a5 Qg Qh Qi MY 528 528 11 [] Rp A6)&&(a5 Qg Qh Qi MY He Rt 11 [di,cV,dh,cU,cZ,cP,cY,b9] Rs a3)))&&(((a5 BD BE BF AA 16 17 7 [] [(Bp,6)] a3)&&(a5 PJ PK PL AH 16 16 8 [] [(BD,8)] a3))&&(a5 Rv Rw Rx zR 16 16 8 [] [(Ru,8)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z00:(((((a5 PN PO PP Ik AC GW 10 [] Ry a3)&&(a5 ER ES ET AA 16 16 7 [] [(F6,7)] a3))&&(((a5 QC QE QF zR Du LX 9 [] RD a3)&&(a5 RE RF RG zR 16 16 8 [] [(OH,8)] a3))&&(a5 RI RJ RK zR 16 16 8 [] [(RH,8)] a3)))&&(((a5 RM RN RO Jn 16 16 7 [] [(DX,7)] a3)&&(a5 RP RQ RO RR 16 16 8 [] [(RM,8)] a3))&&(a5 RS RT RU Pi Cr RW 10 [] RV a3)))&&(((a5 RZ R0 R1 R2 16 16 12 [] [(PN,12)] Ak)&&(a5 RZ R0 R1 R2 16 15 12 [cY] [(PT,13)] Bc))&&(a5 RZ R0 R1 R2 16 16 12 [cZ,cY] [(Qd,12)] JV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z01:((a5 RZ R0 R1 R2 Jv R4 12 [dh,cZ,cY] R3 a3)&&(a5 Sa Sb Sc AH Cr Se 10 [] Sd Ak))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z02:(((((((a5 Sj Hn Sk CS AC Sm 10 [] Sl zI)&&(a5 Sn So Sq AH AC Ss 10 [] Sr zI))&&(a5 Sv 5200 Sw Ai 16 16 6 [] [(Su,6)] Ak))&&(a5 Sy Ay Sz ND AC SB 10 [] SA zI))&&((((a5 SC SD SE AA 16 16 9 [] [(Al,9)] zI)&&(a5 C5 C6 C7 C8 16 16 9 [] [(Al,9)] zI))&&(a5 Bv Bw Bx y4 528 561 8 [] SI Br))&&(a5 ED SK SM AA AC Bo 10 [] SN SH)))&&((((a5 SP SK SQ zR 16 16 11 [] [(ED,11)] SH)&&(a5 AI AK AL zM 16 17 8 [] [(Fz,7)] CH))&&(a5 HL SV SW AA AC AD 10 [] SX SH))&&(a5 OM FR ON zR 16 16 11 [] [(CE,11)] CH)))&&((((a5 zJ zK zL zM 16 17 8 [] [(zH,7)] SY)&&(a5 CG CI CJ y4 16 17 8 [] [(zC,7)] Gc))&&(a5 Hm Hn Ho C8 Cr S1 10 [] S0 SZ))&&(a5 Dd FH FI C8 AC Bo 10 [] S4 SY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z03:(((((((a5 QC QE QF zR AC GI 11 [] S8 S5)&&(a5 Hy Te Tf C8 Cr Th 10 [] Tg S9))&&(a5 Os Ot Ou zR 16 16 11 [] [(Hy,11)] S9))&&(a5 QN QO QP EM Du Tl 10 [] Tk FW))&&((((a5 Iu Iv Iw AH Cr To 11 [] Tn SY)&&(a5 KS KT KU C8 Cr Tt 10 [] Ts NR))&&(a5 Tw Tx Ty AH 16 16 11 [] [(Tu,11)] FZ))&&(a5 TA TB TC zR 16 16 11 [] [(DQ,11)] Tz)))&&((((a5 TE Mg TF zR AC Bo 10 [] TG Ak)&&(a5 TH TI TJ EY 16 16 11 [] [(TE,11)] Ak))&&(a5 Hm Hn Ho C8 16 17 8 [] [(Hg,7)] Ak))&&(a5 DF DG DH zM 16 16 6 [] [(zC,6)] zI)))&&((((a5 GE GF GG zR Cr TL 10 [] TK Ak)&&(a5 TM TN GG TO 16 16 11 [] [(GE,11)] Ak))&&(a5 TP TQ TR CS 16 16 10 [] [(DL,10)] Ak))&&(a5 Iu Iv Iw AH 16 16 10 [] [(Ow,10)] Be)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z04:(((((a5 Jb Jc Jd zR 16 16 10 [] [(JM,10)] Ak)&&(a5 TS TT TU ND 16 16 10 [] [(K5,10)] Ak))&&(((a5 Bk Bl Bm AA 16912 17968 9 [] TX AQ)&&(a5 TY TZ T0 CS 16 16 10 [] [(Bk,10)] Ak))&&(a5 DL DM DN AA AC K2 9 [] T2 BL)))&&((a5 TY TZ T0 CS 528 528 10 [] T3 Be)&&(a5 TY TZ T0 CS 16 16 10 [] [(ED,10)] zI)))&&(((a5 TY TZ T0 CS 528 528 10 [] T4 AQ)&&(a5 TY TZ T0 CS No T7 10 [cU,dg,cP,cY] T6 a3))&&(a5 Ax Ay Az AA Cr Gi 8 [] T8 a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z05:((((((a5 EV EW EX EY He Ub 11 [] Ua a3)&&(a5 Uc CQ Ud Ik 528 528 10 [] Ue a3))&&(a5 GE GF GG zR 528 528 9 [] Uf a3))&&(((a5 TA TB TC zR CC Ui 9 [] Uh a3)&&(a5 Uj GF Uk EY 528 528 10 [] Ul a3))&&(a5 Un Uo Up AA 528 528 7 [] Uq a3)))&&(((a5 Lj Lk Ll Jn 528 528 7 [] Us a3)&&(a5 Sa Sb Sc AH He Uy 9 [] Ux a3))&&(a5 UA QO UB AH AC UD 9 [] UC a3)))&&((((a5 SP SK SQ zR Du UJ 9 [] UH a3)&&(a5 TE Mg TF zR 16 16 10 [] [(Mf,10)] Be))&&(a5 TE Mg TF zR He UO 9 [cP] UN a3))&&(a5 Bk Bl Bm AA 528 528 8 [] UP a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z06:((((((a5 UQ EW UR R2 UT UU 12 [] US a3)&&(a5 JM JN JO EM 16 16 9 [] [(BS,9)] Be))&&(a5 Hm Hn Ho C8 16 16 8 [] [(UV,8)] Av))&&(((a5 JM JN JO EM 16 17 8 [] [(BS,7)] zU)&&(a5 Ar As At y4 16 16 6 [] [(Aq,6)] zI))&&(a5 Kh Ki Kj EM 16 17 8 [] [(IS,7)] zU)))&&(((a5 Hm Hn Ho C8 528 593 8 [] UY JV)&&(a5 Jb Jc Jd zR 16 16 10 [] [(JM,10)] Nl))&&(a5 Jb Jc Jd zR Cb U1 10 [cP] U0 zU)))&&(((a5 U5 U6 IE CS 16 16 9 [] [(IC,9)] zU)&&(a5 U5 U6 IE CS 528 561 9 [b9] U7 zD))&&(a5 U5 U6 IE CS 16 16 9 [cV,b9] [(IC,9)] Bc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z07:(((a5 U5 U6 IE CS AC U9 9 [cZ,cV,b9] U8 a3)&&(a5 Va Vc Vd Ik 16 16 11 [] [(Jb,11)] Vb))&&(a5 Va Vc Vd Ik 16 15 11 [b9] [(B7,12)] Ve))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z08:((a5 Va Vc Vd Ik CC Vg 11 [cP,b9] Vf Kd)&&(a5 Iq Ir Is zR 16 16 10 [] [(Jg,10)] Vb))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z09:((((a5 Iq Ir Is zR Cb Vi 10 [b9] Vh Kd)&&(a5 Bb 45634 137 yY 0 0 4 [] dk a3))&&(a5 Vn Vp Vq y4 16 19 8 [] [(Vm,5)] Vo))&&(a5 G2 Hb Hc CS 16 17 10 [] [(Vn,9)] Vo))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0a:((((a5 G2 Hb Hc CS Cr Vs 10 [b9] Vr BL)&&((a5 Vu Vv Vw GU 16 16 7 [] [(Cv,7)] a3)&&(a5 Vx Vy Vz ND Du VB 9 [] VA a3)))&&((a5 VD VE TC EY Cr VG 10 [] VF a3)&&(a5 VH VI Uk R2 528 528 11 [] VJ a3)))&&((a5 Sn So Sq AH AC GW 9 [] VK a3)&&(a5 KK KL KM AH 16 16 10 [] [(KS,10)] Nl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0b:((((a5 KK KL KM AH VO VP 10 [cP] VN zU)&&(a5 Bk Bl Bm AA Cr VS 9 [] VR BL))&&(a5 VT An VU GU 16 16 9 [] [(Al,9)] BL))&&((a5 VY VZ FI CS CC V1 10 [] V0 zD)&&(a5 V2 V3 V4 zM 16 16 6 [] [(DS,6)] zD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0c:((((a5 GE GF GG zR Cb V6 10 [] V5 zD)&&((a5 Al An Ao zM 16 17 7 [] [(BK,6)] AQ)&&(a5 Ax Ay Az AA CC Wb 9 [] Wa zD)))&&((a5 Mz MA 82316 EM 16 16 8 [] [(Dm,8)] zD)&&(a5 Mj Pr Ps AA 16 16 8 [] [(KI,8)] Bc)))&&((a5 EV EW EX EY 16 17 12 [] [(CP,11)] Wd)&&(a5 EV EW EX EY 16 17 12 [b9] [(CP,11)] We)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0d:(((((((a5 EV EW EX EY UT Wg 12 [cP,b9] Wf zD)&&(a5 Wh Wi Wj TO 16 16 11 [] [(TS,11)] Ak))&&(a5 TS TT TU ND 16 16 10 [] [(K5,10)] zI))&&(a5 Wh Wi Wj TO 16 16 11 [] [(TS,11)] zI))&&((((a5 TS TT TU ND 16 16 10 [] [(Nx,10)] JV)&&(a5 Wh Wi Wj TO 16 16 11 [] [(TS,11)] JV))&&(a5 TS TT TU ND 16 16 10 [] [(M4,10)] Bc))&&(a5 Wh Wi Wj TO 16 16 11 [] [(TS,11)] A6)))&&((((a5 Wl Wm Wn CS 16 16 10 [] [(Bk,10)] Av)&&(a5 Wh Wi Wj TO 16 16 11 [] [(Wl,11)] Av))&&(a5 TS TT TU ND 528 528 10 [] Wo Be))&&(a5 TP TQ TR CS 528 528 10 [] Wp Be)))&&((((a5 Wh Wi Wj TO 528 528 11 [] Wq Be)&&(a5 Wl Wm Wn CS 528 528 10 [] Ws AQ))&&(a5 Wh Wi Wj TO 528 528 11 [] Wt AQ))&&(a5 TS TT TU ND 16 16 10 [] [(GS,10)] zD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0e:(((((((a5 Bk Bl Bm AA 16 16 9 [] [(AM,9)] zD)&&(a5 Wl Wm Wn CS 528 560 10 [] Wu zD))&&(a5 Wh Wi Wj TO 528 528 11 [] Wt zD))&&(a5 Wh Wi Wj TO Du Ww 11 [cV,cU,cP,dj,di,dh,dg,cY] Wv a3))&&((((a5 KP KQ KR EY 16 16 11 [] [(KK,11)] zU)&&(a5 KP KQ KR EY 16 16 11 [] [(KX,11)] Ak))&&(a5 La Lb Lc AA 16 16 8 [] [(Wx,8)] Bc))&&(a5 Lm Ln Lo zR AC KH 10 [] Wy Bc)))&&((((a5 KP KQ KR EY 16 16 11 [] [(Lm,11)] Bc)&&(a5 TP TQ TR CS Cr WB 10 [] WA AQ))&&(a5 KP KQ KR EY 16 16 11 [] [(TP,11)] AQ))&&(a5 Lm Ln Lo zR 16 16 10 [] [(Dq,10)] zD)))&&((((a5 AE AF AG AH 16 16 10 [] [(DB,10)] zD)&&(a5 KP KQ KR EY 528 528 11 [] WC zD))&&(a5 KP KQ KR EY 16 16 11 [] [(Ml,11)] JV))&&(a5 JA JB JC C8 16 16 7 [] [(Nf,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z0f:((a5 KP KQ KR EY Cb WE 11 [dh,cV,dg,cU,cZ,cP,cY,b9] WD a3)&&(a5 C5 C6 C7 C8 528 528 8 [] WF a3))=true:=by decide +kernel
lemma dl:V yX a3 5:=b8 (G (G Xb)) (G (G Xm)) a4 (G (G ZD))
lemma dm:V yZ y3 8:=b8 (H (G Xb)) (H (G Xm)) (I (b7 3838 dl) a4) (H (G ZD))
lemma dq:V zC zD 6:=b8 (F (G Xb)) (F (G Xm)) a4 (F (G ZD))
lemma dr:V zH zI 6:=Z (F (G XN)) dq
lemma du:V zO zA 11:=b8 (G (H Xb)) (G (H Xm)) (I (Z (G (G XN)) dm) (I (Z (H (G XN)) dm) (I (Z (G (H XN)) (b8 (E (G Xb)) (E (G Xm)) (I (b5 (E (G XN)) dr) a4) (E (G ZD)))) a4))) (G (H ZD))
lemma dv:V zT zU 5:=b8 (H (H Xb)) (H (H Xm)) a4 (H (H ZD))
lemma dw:V zT zI 5:=Z (H (H XN)) dv
lemma dz:V zT Ak 5:=Z (E (H XN)) dv
lemma dD:V Aq zI 5:=Z (F (F XN)) dv
lemma dE:V Ar y3 8:=b8 (G (F Xb)) (G (F Xm)) (I (b5 (E (G XN)) dD) a4) (G (F ZD))
lemma dG:V zJ zI 7:=b8 (E (G Xb)) (E (G Xm)) (I dr a4) (H (F ZD))
lemma dP:V AI AJ 8:=b8 (E (F Xb)) (E (F Xm)) (I (b5 (F (E XN)) dq) a4) (G (E ZD))
lemma dR:V AP AQ 6:=Z (G (G XO)) dq
lemma dS:V AR AS 8:=b8 (G (E Xb)) (G (E Xm)) (I (b5 (H (G XO)) dR) a4) (H (E ZD))
lemma dU:V AW AQ 5:=b8 (H (E Xb)) (H (E Xm)) a4 (F (E ZD))
lemma dW:V AI A7 8:=b8 (E (F Xb)) (F (E Xm)) (I (b5 (G (H XO)) (Z (E (G XO)) dU)) a4) (E (E ZD))
lemma dY:V Bb Bc 5:=b8 (F (E Xb)) (E (E Xm)) a4 (G (G ZE))
lemma ea:V Bf A7 8:=b8 (E (E Xb)) (G (G Xn)) (I (b5 (E (H XO)) (Z (F (H XO)) dY)) a4) (H (G ZE))
lemma ed:V Bp Be 6:=b8 (H (G Xc)) (F (G Xn)) a4 (E (G ZE))
lemma ee:V Bf Br 8:=b8 (E (E Xb)) (E (G Xn)) (I (b5 (H (F XO)) ed) a4) (G (H ZE))
lemma eg:V Bs Ak 6:=Z (E (F XO)) dq
lemma eh:V AR Br 8:=b8 (G (E Xb)) (G (H Xn)) (I (b5 (G (E XO)) eg) a4) (H (H ZE))
lemma ej:V AM AS 8:=Z (F (E XO)) dW
lemma el:V Bp Ak 6:=Z (E (E XO)) ed
lemma em:V Bv Ak 7:=b8 (F (G Xc)) (F (H Xn)) (I el a4) (E (H ZE))
lemma eo:V Bz Be 6:=Z (H (G XP)) ed
lemma er:V BD Be 9:=b8 (E (G Xc)) (E (H Xn)) (I (Z (G (G XP)) em) (I eo (I (Z (F (G XP)) ed) a4))) (G (F ZE))
lemma eu:V BN BL 6:=Z (H (H XP)) ed
lemma ev:V Al BL 8:=b8 (E (H Xb)) (G (F Xn)) (I (Z (G (H XP)) ed) (I eu a4)) (H (F ZE))
lemma ew:V Ap Be 8:=Z (F (H XP)) ev
lemma ex:V BK zI 6:=Z (E (H XP)) ed
lemma ey:V BN zI 6:=Z (G (F XP)) ed
lemma ez:V Al zI 8:=b8 (E (H Xb)) (H (F Xn)) (I ex (I ey (I dw a4))) (F (F ZE))
lemma eB:V BS Be 8:=Z (H (F XP)) ez
lemma eC:V BU Be 7:=Z (F (F XP)) em
lemma eE:V BW zI 7:=b8 (G (H Xc)) (F (F Xn)) (I ex a4) (E (F ZE))
lemma eF:V BZ Be 7:=Z (G (E XP)) eE
lemma eH:V B7 Be 11:=b8 (H (H Xc)) (E (F Xn)) (b3 er (Z (E (G XP)) er) ew eB (b3 eC (Z (E (F XP)) em) eF (Z (H (E XP)) eE) a4)) (G (E ZE))
lemma eI:V Cd Be 6:=Z (F (E XP)) dq
lemma eJ:V Cf Be 5:=b8 (F (H Xc)) (G (E Xn)) a4 (H (E ZE))
lemma eL:V Cl a3 5:=Z (G (G XQ)) dl
lemma eM:V Cm Be 9:=b8 (E (H Xc)) (H (E Xn)) (I eI (b3 eJ (b7 4093 dl) (b7 4093 (Z (E (E XP)) dl)) (b7 4093 eL) a4)) (F (E ZE))
lemma eN:V Ct Av 9:=Z (H (G XQ)) eM
lemma eO:V AW Bc 5:=b8 (H (E Xb)) (H (E Xm)) a4 (E (E ZE))
lemma eQ:V Bf A6 7:=b8 (E (E Xb)) (F (E Xn)) (I (Z (F (G XQ)) eO) a4) (O (O (G ZF)))
lemma eS:V AZ Bc 5:=Z (G (H XQ)) dU
lemma eT:V Cx Ak 5:=b8 (G (F Xc)) (E (E Xn)) a4 (N (O (G ZF)))
lemma eU:V Cx Bc 5:=Z (H (H XQ)) eT
lemma eV:V zC a3 5:=b8 (F (G Xb)) (G (G Xo)) a4 (N (G ZF))
lemma eW:V Bp a3 5:=b8 (H (G Xc)) (H (G Xo)) a4 (G (H ZF))
lemma eX:V Cy Bc 9:=b8 (H (F Xc)) (F (G Xo)) (I (Z (E (G XQ)) eQ) (I eS (I eU (b3 (b7 3967 eV) (b7 3967 dl) (b7 3967 eL) (b7 3967 eW) a4)))) (H (H ZF))
lemma eY:V CE Av 9:=Z (F (H XQ)) eX
lemma eZ:V CG CH 8:=b8 (F (F Xc)) (E (G Xo)) (I (b5 (E (H XQ)) dq) a4) (F (H ZF))
lemma fb:V yZ CN 8:=b8 (H (G Xb)) (G (H Xo)) (I (b5 (H (F XQ)) eU) a4) (E (H ZF))
lemma fg:V CV a3 5:=Z (F (E XQ)) eW
lemma fh:V AR a3 7:=b8 (G (E Xb)) (F (H Xo)) (I (Z (G (E XQ)) eV) (I (Z (H (E XQ)) eW) (I fg a4))) (H (F ZF))
lemma fj:V Bt a3 7:=Z (E (E XQ)) fh
lemma fk:V CV Be 6:=Z (G (G XR)) ed
lemma fl:V CY a3 5:=Z (H (G XR)) dl
lemma fm:V Bk Be 9:=b8 (G (G Xc)) (E (H Xo)) (I (b7 4093 fj) (I fk (I (b7 4093 fl) a4))) (F (F ZF))
lemma fo:V Bk Av 9:=Z (F (G XR)) fm
lemma fp:V C1 Ak 6:=Z (E (G XR)) ed
lemma fr:V C4 a3 5:=Z (H (H XR)) dl
lemma fs:V C5 Ak 9:=b8 (G (E Xc)) (G (F Xo)) (I (b7 4031 fj) (b3 fp dz (Z (G (H XR)) eT) (b7 4031 fr) a4)) (E (F ZF))
lemma fw:V De Bc 7:=b8 (H (E Xc)) (H (F Xo)) (I (Z (G (F XR)) dq) a4) (G (E ZF))
lemma fx:V Di zD 7:=Z (H (F XR)) fw
lemma fz:V Dm zD 7:=b8 (F (E Xc)) (F (F Xo)) (I (Z (F (F XR)) eO) a4) (H (E ZF))
lemma fB:V Do zD 5:=Z (E (F XR)) eT
lemma fD:V Cd a3 5:=Z (H (E XR)) eV
lemma fE:V Dq zD 9:=b8 (E (E Xc)) (E (F Xo)) (I fx (I fz (b3 dq fB (Z (G (E XR)) eT) (b7 4087 fD) a4))) (F (E ZF))
lemma fH:V DD AQ 7:=Z (G (G XS)) eQ
lemma fI:V DF AQ 6:=b8 (G (G Xd)) (G (E Xo)) (I (b7 4091 eV) a4) (E (E ZF))
lemma fK:V DJ a3 5:=Z (F (G XS)) eV
lemma fL:V DL AQ 9:=b8 (H (G Xd)) (H (E Xo)) (I (Z (E (E XR)) fw) (I fH (I dR (b3 fI (Z (H (G XS)) eT) (b7 4091 eV) (b7 4091 fK) a4)))) (O (G ZG))
lemma fN:V DS zI 5:=Z (G (H XS)) dU
lemma fQ:V Bz a3 5:=Z (F (H XS)) eW
lemma fR:V Ax zI 9:=b8 (H (F Xb)) (F (E Xo)) (I dG (I dr (I dw (b3 dD fN (Z (H (H XS)) eT) (b7 3839 fQ) a4)))) (N (G ZG))
lemma fT:V DX a3 6:=b8 (F (G Xd)) (E (E Xo)) (I fD a4) (O (O (H ZG)))
lemma fU:V EA a3 6:=Z (G (F XS)) fT
lemma fV:V DL a3 8:=b8 (H (G Xd)) (G (G Xp)) (I fh (I fU a4)) (N (O (H ZG)))
lemma fW:V ED a3 8:=Z (H (F XS)) fV
lemma fX:V EF a3 7:=Z (F (F XS)) fh
lemma fY:V Bf a3 6:=b8 (E (E Xb)) (H (G Xp)) (I eW a4) (N (H ZG))
lemma fZ:V EH a3 6:=Z (E (F XS)) fY
lemma f0:V EJ a3 8:=b8 (E (G Xd)) (F (G Xp)) (I fX (I fZ a4)) (O (F ZG))
lemma f1:V EO a3 8:=Z (G (E XS)) f0
lemma ga:V ER zD 8:=b8 (G (H Xd)) (E (G Xp)) (I (Z (H (E XS)) fI) a4) (N (F ZG))
lemma gg:V Ar CH 8:=b8 (G (F Xb)) (H (H Xp)) (I (b5 (G (G XT)) fN) a4) (N (O (E ZG)))
lemma gi:V Fz zD 6:=Z (F (G XT)) dq
lemma gj:V AI zD 8:=b8 (E (F Xb)) (F (H Xp)) (I dq (I gi (I (b7 4087 eL) a4))) (N (E ZG))
lemma gr:V FN A7 8:=b8 (E (H Xd)) (G (F Xp)) (I (b5 (G (H XO)) (Z (H (F XT)) dY)) a4) (H (G ZH))
lemma gu:V FO AS 8:=Z (F (F XT)) gr
lemma gC:V De FZ 8:=b8 (H (E Xc)) (E (F Xp)) (I (b5 (E (E XT)) eI) (I (b5 (G (G XU)) dY) a4)) (G (H ZH))
lemma gF:V DF Gc 8:=b8 (G (G Xd)) (G (E Xp)) (I (b5 (G (H XU)) dq) (I (b5 (H (H XU)) eg) a4)) (H (H ZH))
lemma gK:V Gk Bc 5:=Z (H (F XU)) eJ
lemma gL:V Gl CN 8:=b8 (F (F Xd)) (F (E Xp)) (I (b5 (H (F XQ)) gK) a4) (E (H ZH))
lemma gP:V F6 AQ 7:=Z (H (E XU)) fw
lemma gQ:V Ct AS 10:=b8 (E (F Xd)) (E (E Xp)) (I (Z (G (F XU)) gr) (I gu (b3 (Z (F (F XU)) gL) (Z (E (F XU)) gL) (b5 (F (E XU)) (Z (G (E XU)) fw)) (b5 (H (G XO)) gP) a4))) (G (F ZH))
lemma gT:V zC Ak 6:=Z (G (G XV)) dq
lemma gU:V DF Ak 7:=b8 (G (G Xd)) (H (G Xq)) (I gT a4) (F (F ZH))
lemma gV:V Gf AQ 7:=Z (H (G XV)) gU
lemma gW:V De Be 7:=b8 (H (E Xc)) (H (F Xo)) (I eI a4) (E (F ZH))
lemma gX:V Ga AQ 7:=Z (F (G XV)) gW
lemma gY:V Gv AQ 6:=Z (E (G XV)) dq
lemma gZ:V ER AQ 9:=b8 (G (H Xd)) (F (G Xq)) (b3 gV gX gP gY a4) (G (E ZH))
lemma hE:V ER A6 9:=Z (G (H XV)) gZ
lemma hU:V GJ A6 8:=Z (H (F XV)) gj
lemma hZ:V GR zD 6:=Z (G (E XV)) (b8 (F (F Xd)) (H (H Xq)) (I gK a4) (E (E ZH)))
lemma ia:V GS zD 9:=b8 (F (E Xd)) (F (H Xq)) (b3 gj fx (Z (E (F XV)) fw) hZ a4) (O (G ZI))
lemma ic:V Ba A6 8:=Z (F (E XV)) gj
lemma ig:V G0 A6 7:=Z (G (G XW)) fz
lemma ij:V Gv A6 6:=Z (F (G XW)) dq
lemma ik:V G2 A6 11:=j8 (c7 cY (E (G XW)) (c0 (a9 (E (E Xd)) (E (H Xq))) (I (b5 (G (H XW)) (b8 (H (E Xd)) (G (H Xq)) (I hU a4) (F (E ZH)))) a4) (N (G ZI))) (c0 (a9 (E (E Xd)) (G (F Xq))) (I hE (b3 (Z (F (F XV)) eM) (Z (H (E XV)) ia) hU ic (b3 (Z (E (E XV)) fw) ig (Z (H (G XW)) dq) ij a4))) (O (H ZI))))
lemma il:V CG Ak 7:=b8 (F (F Xc)) (H (F Xq)) (I el a4) (N (H ZI))
lemma ip:V Bf Be 7:=b8 (E (E Xb)) (F (F Xq)) (I ed a4) (O (F ZI))
lemma iq:V EH zI 7:=Z (E (H XW)) ip
lemma ir:V Hk zI 7:=Z (G (F XW)) dG
lemma it:V Hm zI 9:=b8 (G (G Xe)) (E (F Xq)) (I (Z (H (H XW)) il) (b3 eE (Z (F (H XW)) gU) iq ir a4)) (N (F ZI))
lemma iw:V AI Ak 8:=b8 (E (F Xb)) (G (E Xq)) (I gT (I (Z (F (F XW)) dq) a4)) (O (O (E ZI)))
lemma iy:V Hv Be 9:=b8 (H (G Xe)) (H (E Xq)) (I (Z (E (F XW)) iw) a4) (N (O (E ZI)))
lemma iD:V HF Be 9:=b8 (F (G Xe)) (F (E Xq)) (I (Z (F (E XW)) iw) (I (Z (E (E XW)) dG) a4)) (N (E ZI))
lemma iE:V Fz a3 5:=Z (G (G XX)) eV
lemma iH:V Cy Be 9:=b8 (H (F Xc)) (E (E Xq)) (b3 ed (b7 4093 iE) (b7 4093 dl) (b7 4093 eL) a4) (G ZJ)
lemma iI:V HL Be 9:=Z (H (G XX)) iH
lemma iJ:V Gy a3 7:=Z (F (G XX)) fh
lemma iK:V C5 zU 9:=b8 (G (E Xc)) (G (G Xr)) (I (b7 4094 iJ) (I dv (I (b7 4094 fr) a4))) (O (H ZJ))
lemma iN:V CG Be 7:=b8 (F (F Xc)) (H (F Xq)) (I ed a4) (N (H ZJ))
lemma iP:V HP Be 8:=b8 (E (G Xe)) (H (G Xr)) (I (Z (G (H XX)) iN) a4) (O (F ZJ))
lemma iQ:V Bf Ak 7:=b8 (E (E Xb)) (F (F Xq)) (I el a4) (N (F ZJ))
lemma iS:V HU Be 8:=b8 (G (H Xe)) (F (G Xr)) (I (Z (H (H XX)) iQ) a4) (O (E ZJ))
lemma iU:V HY a3 6:=Z (E (H XX)) fY
lemma iV:V HZ a3 6:=Z (G (F XX)) fY
lemma iY:V Ic a3 8:=b8 (H (H Xe)) (E (G Xr)) (I iU (b3 iV (Z (H (F XX)) eV) (Z (F (F XX)) eV) dl a4)) (N (E ZJ))
lemma iZ:V Ih Be 12:=b8 (F (H Xe)) (G (H Xr)) (I (Z (H (F XW)) it) (I (Z (G (E XW)) iy) (I (Z (H (E XW)) iy) (b3 iD iI (Z (E (G XX)) iK) eB (b3 iP iS (Z (F (H XX)) iS) (b7 4093 iY) a4))))) (O (O (G ZK)))
lemma jc:V Ic AQ 9:=b8 (H (H Xe)) (H (H Xr)) (I (Z (G (E XX)) gj) a4) (N (O (G ZK)))
lemma je:V HA A6 9:=Z (F (E XX)) iy
lemma ji:V Hv zD 9:=b8 (H (G Xe)) (G (F Xr)) (I gj a4) (N (O (H ZK)))
lemma jm:V Iz A6 9:=Z (F (G XY)) fE
lemma jo:V IC zU 8:=b8 (H (F Xe)) (F (F Xr)) (I (Z (E (G XY)) fz) a4) (O (O (F ZK)))
lemma jp:V IC A6 8:=Z (G (H XY)) jo
lemma jr:V zH a3 5:=Z (F (H XY)) eV
lemma js:V zJ a3 6:=b8 (E (G Xb)) (E (F Xr)) (I jr a4) (N (O (F ZK)))
lemma jt:V IH a3 6:=Z (E (H XY)) js
lemma jv:V EH zD 7:=Z (G (F XY)) eQ
lemma jw:V Hm zD 8:=b8 (G (G Xe)) (H (E Xr)) (I jv a4) (O (O (E ZK)))
lemma jA:V Ar zD 7:=b8 (G (F Xb)) (F (E Xr)) (I (Z (E (F XY)) eO) a4) (N (O (E ZK)))
lemma jC:V IU a3 6:=Z (H (E XY)) js
lemma jD:V IW a3 7:=b8 (E (F Xe)) (E (E Xr)) (I jC a4) (N (E ZK))
lemma jE:V I9 a3 7:=Z (F (E XY)) jD
lemma jF:V Ja a3 7:=Z (E (E XY)) jD
lemma jH:V Jg A6 9:=Z (G (G XZ)) iH
lemma jJ:V Ji A6 7:=Z (F (G XZ)) dG
lemma jL:V Jp A6 8:=b8 (F (E Xe)) (F (G Xs)) (I jJ a4) (F ZL)
lemma jQ:V Jy BL 7:=Z (G (F XZ)) ip
lemma jR:V JA BL 9:=b8 (E (E Xe)) (F (H Xs)) (I ev (I (Z (E (H XZ)) il) (I jQ a4))) (G (G ZN))
lemma jS:V JA Ak 9:=Z (H (F XZ)) jR
lemma jX:V JL Ak 6:=Z (H (E XZ)) ed
lemma jY:V JM Ak 9:=b8 (H (G Xf)) (G (F Xs)) (I (Z (F (F XZ)) ev) (I (Z (G (E XZ)) (b8 (G (G Xf)) (E (H Xs)) (I (Z (E (F XZ)) ed) a4) (H (G ZN)))) (I jX a4))) (F (G ZN))
lemma jZ:V JQ Ak 10:=b8 (F (G Xf)) (H (F Xs)) (I jS (I jY a4)) (E (G ZN))
lemma kd:V FN CN 8:=b8 (E (H Xd)) (F (F Xs)) (I (b5 (H (F XQ)) dY) a4) (H (H ZN))
lemma kf:V J0 A7 10:=b8 (E (G Xf)) (E (F Xs)) (b3 (Z (E (E XZ)) (b8 (E (F Xb)) (E (F Xm)) (I (b5 (G (E XO)) gT) a4) (G (H ZN)))) (Z (G (G Ya)) ee) (Z (H (G Ya)) fb) (Z (F (G Ya)) kd) a4) (F (H ZN))
lemma km:V Ka JV 9:=Z (F (H Ya)) jY
lemma ko:V AI zI 7:=b8 (E (F Xb)) (H (E Xs)) (I (b7 3839 eV) a4) (G (F ZN))
lemma kq:V Hv Kd 8:=b8 (H (G Xe)) (F (E Xs)) (I (Z (G (F Ya)) ko) a4) (H (F ZN))
lemma ks:V Kf Ak 6:=b8 (H (H Xf)) (E (E Xs)) (I dz a4) (F (F ZN))
lemma kt:V Kh Ak 8:=b8 (F (H Xf)) (G (G Xt)) (I ks a4) (E (F ZN))
lemma kx:V Kt Be 7:=Z (H (H YA)) il
lemma kz:V zH Be 6:=Z (F (H YA)) dq
lemma kA:V zJ Be 7:=b8 (E (G Xb)) (E (G Xm)) (I kz a4) (G (G ZO))
lemma kC:V DX Be 7:=b8 (F (G Xd)) (H (H Xt)) (I eI a4) (H (G ZO))
lemma kD:V Kw Be 7:=Z (G (F YA)) kC
lemma kE:V Kx Be 9:=b8 (G (F Xf)) (F (H Xt)) (I kx (I eC (b3 (b8 (H (F Xd)) (G (H Xt)) (I eI a4) (E (E ZN))) kA (Z (E (H YA)) iQ) kD a4))) (F (G ZO))
lemma kG:V CK Be 7:=Z (F (F YA)) il
lemma kH:V KE Be 7:=Z (E (F YA)) il
lemma kL:V KP Be 12:=b8 (F (F Xf)) (H (F Xt)) (I (b8 (H (F Xf)) (G (F Xt)) (I kE (I (Z (H (F YA)) kE) (b3 (b8 (H (F Xb)) (E (H Xt)) (b3 ew kG kA kH a4) (E (G ZO))) eB (Z (G (E YA)) ez) kx (b3 kG kH kD ed a4)))) (G (H ZO))) a4) (H (H ZO))
lemma kM:V KS Be 9:=b8 (E (F Xf)) (F (F Xt)) (I eB a4) (F (H ZO))
lemma kQ:V DL Ak 9:=b8 (H (G Xd)) (E (F Xt)) (b3 gU (Z (F (E YA)) ip) (Z (E (E YA)) kC) (b7 4031 fh) a4) (E (H ZO))
lemma kR:V KX Ak 10:=b8 (G (E Xf)) (G (E Xt)) (I (Z (H (E YA)) kM) (I kQ a4)) (G (F ZO))
lemma kS:V JA Be 9:=b8 (E (E Xe)) (H (E Xt)) (I eB a4) (H (F ZO))
lemma kV:V DL zI 9:=b8 (H (G Xd)) (F (E Xt)) (b3 ey (Z (H (G YB)) dq) (b7 3839 eV) (b7 3839 fg) a4) (F (F ZO))
lemma kY:V K5 Be 9:=b8 (H (E Xf)) (G (G Xu)) (I kD (b3 (Z (F (G YB)) dq) kz (b7 4093 eV) (b7 4093 fK) a4)) (G (E ZO))
lemma kZ:V K5 zI 9:=Z (E (G YB)) kY
lemma la:V La zI 8:=b8 (F (E Xf)) (H (G Xu)) (I ir a4) (H (E ZO))
lemma lc:V Ku a3 6:=Z (G (H YB)) fY
lemma lf:V Lf a3 6:=b8 (E (E Xf)) (F (G Xu)) (I (Z (H (H YB)) eW) a4) (F (E ZO))
lemma lh:V Kx a3 8:=b8 (G (F Xf)) (E (G Xu)) (I lc (b3 lf (Z (F (H YB)) eV) jr eW a4)) (E (E ZO))
lemma lj:V Lm zI 10:=b8 (H (G Xg)) (H (H Xu)) (b3 kZ la (b7 3839 lh) (b8 (G (G Xg)) (G (H Xu)) (I dG a4) (G (G ZP))) a4) (H (G ZP))
lemma lk:V Lq zI 8:=Z (E (H YB)) ez
lemma ll:V Lr zI 9:=b8 (F (G Xg)) (F (H Xu)) (I lk (I iq a4)) (F (G ZP))
lemma lp:V KP zI 12:=j8 (c7 cY (H (F YB)) (c0 (a9 (F (F Xf)) (G (F Xu))) (I (b5 (F (F YB)) kR) a4) (G (H ZP))) (c7 cZ (E (F YB)) (c0 (a9 (F (F Xf)) (G (F Xu))) (I (b5 (G (E YB)) (b8 (G (E Xf)) (E (E Xt)) (I (Z (G (G YB)) kS) (I kV a4)) (E (F ZO)))) a4) (H (H ZP))) (c0 (a9 (F (F Xf)) (H (F Xu))) (b3 lj it kV fR (b3 ll ez la (Z (G (F YB)) (b8 (E (G Xg)) (E (H Xu)) (I jQ a4) (E (G ZP)))) a4)) (F (H ZP)))))
lemma lr:V Lm BL 10:=b8 (H (G Xg)) (F (F Xu)) (I (Z (H (E YB)) kY) a4) (E (H ZP))
lemma ly:V KC a3 8:=Z (F (G YC)) lh
lemma lz:V CG a3 6:=b8 (F (F Xc)) (G (E Xu)) (I eV a4) (H (F ZP))
lemma lA:V Hg a3 6:=Z (E (G YC)) lz
lemma lB:V Lw a3 7:=b8 (E (G Xg)) (H (E Xu)) (I lA a4) (F (F ZP))
lemma lD:V LK a3 6:=Z (H (H YC)) lf
lemma lF:V LO a3 7:=b8 (H (H Xg)) (E (E Xu)) (I fT a4) (G (E ZP))
lemma lG:V Au a3 6:=Z (F (H YC)) js
lemma lH:V LQ a3 7:=b8 (F (H Xg)) (G (G Xv)) (I lG a4) (H (E ZP))
lemma lI:V LT a3 9:=b8 (E (H Xg)) (H (G Xv)) (I ly (I (Z (G (H YC)) lB) (b3 (b8 (G (H Xg)) (F (E Xu)) (I lD a4) (E (F ZP))) lF lH iU a4))) (F (E ZP))
lemma lK:V LZ Be 8:=b8 (G (F Xg)) (F (G Xv)) (I (Z (E (H YC)) ip) a4) (E (E ZP))
lemma lZ:V Cv a3 6:=Z (E (F YD)) fY
lemma ma:V Cy a3 8:=b8 (H (F Xc)) (G (F Xv)) (I fY (b3 lZ eV iE dl a4)) (F (H ZQ))
lemma mb:V Dq a3 7:=b8 (E (E Xc)) (H (F Xv)) (I lz a4) (E (H ZQ))
lemma md:V De a3 6:=b8 (H (E Xc)) (F (F Xv)) (I fD a4) (G (F ZQ))
lemma me:V Cm a3 7:=b8 (E (H Xc)) (E (F Xv)) (I md a4) (H (F ZQ))
lemma mf:V yZ a3 6:=b8 (H (G Xb)) (G (E Xv)) (I dl a4) (F (F ZQ))
lemma mh:V Mz a3 7:=b8 (G (E Xg)) (H (E Xv)) (I (Z (G (E YD)) mf) a4) (E (F ZQ))
lemma mi:V MB a3 9:=b8 (H (E Xg)) (F (E Xv)) (b3 ma mb me mh a4) (G (E ZQ))
lemma mj:V Hk a3 6:=Z (H (E YD)) js
lemma mk:V La a3 7:=b8 (F (E Xf)) (E (E Xv)) (I mj a4) (H (E ZQ))
lemma mm:V LZ a3 7:=b8 (G (F Xg)) (G (G Xw)) (I lc a4) (F (E ZQ))
lemma mr:V ML a3 7:=b8 (E (E Xg)) (F (G Xw)) (I fT (I (Z (E (E YD)) md) a4)) (O (O (G ZR)))
lemma ms:V MO a3 7:=Z (G (G YE)) mr
lemma mt:V MP a3 9:=b8 (G (G Xh)) (E (G Xw)) (I lh (I (Z (F (E YD)) mk) (b3 mm (b8 (F (E Xg)) (H (G Xw)) (I lf a4) (E (E ZQ))) ms fY a4))) (N (O (G ZR)))
lemma mv:V HL a3 8:=Z (F (G YE)) ma
lemma mw:V Mo a3 8:=Z (E (G YE)) ma
lemma mx:V MU a3 8:=Z (G (H YE)) lh
lemma mz:V K5 Ak 9:=Z (H (H YE)) kY
lemma mD:V MB Be 10:=b8 (H (E Xg)) (E (H Xw)) (I eM (I iH a4)) (N (H ZR))
lemma mF:V M4 Be 9:=Z (G (F YE)) eM
lemma mG:V Mo Be 9:=Z (H (F YE)) iH
lemma mR:V MV Be 12:=j8 (c7 b9 (E (E YE)) (c0 (a9 (H (G Xh)) (G (E Xw))) (I (b5 (G (G YF)) mD) a4) (F (E ZR))) (c7 cU (H (G YF)) (c0 (a9 (H (G Xh)) (G (E Xw))) (I (b5 (F (G YF)) (Z (E (H YE)) mD)) a4) (E (E ZR))) (c0 (a9 (H (G Xh)) (H (E Xw))) (I kE (b3 kY eM mF iH (b3 iI mG (b8 (E (E Xc)) (G (F Xw)) (I gW a4) (O (O (F ZR)))) (b8 (F (G Xh)) (H (F Xw)) (I ip a4) (N (O (F ZR)))) (b3 (b8 (E (G Xh)) (F (F Xw)) (I (Z (F (F YE)) fw) a4) (N (F ZR))) (Z (G (E YE)) (b8 (F (E Xf)) (H (G Xu)) (I (Z (E (F YE)) kA) a4) (G (E ZR)))) lK (b8 (G (H Xh)) (E (F Xw)) (I (Z (H (E YE)) iN) (I (Z (F (E YE)) iN) a4)) (H (E ZR))) a4)))) (O (O (G ZS))))))
lemma mS:V Dq Bc 9:=Z (E (G YF)) fE
lemma mU:V HL Bc 9:=Z (G (H YF)) eX
lemma mZ:V Cy zD 9:=b8 (H (F Xc)) (H (G Xx)) (I gj a4) (N (H ZS))
lemma nd:V MB zD 10:=b8 (H (E Xg)) (F (G Xx)) (I mZ (I fE a4)) (O (O (F ZS)))
lemma ng:V AI a3 6:=b8 (E (F Xb)) (G (H Xx)) (I eV a4) (N (F ZS))
lemma ni:V Nx a3 7:=b8 (F (H Xh)) (H (H Xx)) (I (Z (F (H YF)) ng) a4) (O (O (E ZS)))
lemma nj:V NA a3 9:=b8 (E (H Xh)) (F (H Xx)) (b3 mw ni mh mm a4) (N (O (E ZS)))
lemma nl:V NF a3 6:=Z (E (H YF)) fT
lemma nm:V NH a3 6:=Z (G (F YF)) fT
lemma np:V LH a3 6:=Z (E (F YF)) md
lemma nr:V K5 a3 8:=b8 (H (E Xf)) (E (H Xx)) (I fU (I nl (I nm (b3 (Z (H (F YF)) md) (Z (F (F YF)) md) np (Z (G (E YF)) md) a4)))) (N (E ZS))
lemma nt:V NM a3 8:=Z (H (E YF)) nr
lemma nx:V MV a3 11:=j8 (c7 b9 (E (E YF)) (t5 [] (b8 (H (G Xh)) (G (H Xw)) (I (b7 4094 mi) (I (b7 4094 mt) (b3 (b7 4094 (Z (H (G YE)) mt)) (b7 4094 ma) (b7 4094 mv) (b7 4094 mw) (b3 (b7 4094 lh) (b7 4094 mx) (b7 4094 me) (b7 4094 mk) a4)))) (N (G ZR)))) (c7 cY (G (G YG)) (t5 [b9] (b8 (H (G Xh)) (F (H Xw)) (I (b8 (H (G Xg)) (H (H Xw)) (b3 mz el (Z (F (H YE)) ed) (b7 4031 mj) a4) (O (O (H ZR)))) a4) (N (O (H ZR))))) (c7 cP (H (G YG)) (t5w [cY,b9] (by decide) mR) (c7 cZ (F (G YG)) (t5 [cP,cY,b9] (b8 (H (G Xh)) (G (G Xx)) (I (b8 (H (E Xg)) (F (E Xw)) (I mS a4) (N (O (G ZS)))) (I (b8 (H (H Xh)) (E (E Xw)) (I mU a4) (N (G ZS))) a4)) (O (O (H ZS))))) (c7 cU (E (G YG)) (t5w [cZ,cP,cY,b9] (by decide) (Z (H (H YF)) mR)) (c7 dg (G (H YG)) (t5 [cU,cZ,cP,cY,b9] (b8 (H (G Xh)) (F (H Xw)) (I lj a4) (N (O (H ZS))))) (c7 cV (H (H YG)) (t5 [dg,cU,cZ,cP,cY,b9] (b8 (H (G Xh)) (E (G Xx)) (I nd a4) (N (O (F ZS))))) (c0 (a9 (H (G Xh)) (G (F Xx))) (I mi (I nj (I mt (b3 nt ma mv mw (b3 lh mx (Z (F (E YF)) me) mh a4))))) (G (G ZT))))))))))
lemma ny:V J0 JV 9:=Z (F (H YG)) iH
lemma nA:V AR NR 8:=b8 (G (E Xb)) (H (F Xx)) (I (b5 (G (F YG)) fk) a4) (H (G ZT))
lemma nD:V Nv JV 8:=Z (E (F YG)) iw
lemma nF:V Nx JV 9:=b8 (F (H Xh)) (F (F Xx)) (I nD (I (Z (G (E YG)) fw) a4)) (F (G ZT))
lemma nG:V KI JV 8:=Z (H (E YG)) ev
lemma nH:V Cm zD 8:=b8 (E (H Xc)) (E (F Xx)) (I hZ a4) (E (G ZT))
lemma nK:V Jg zU 9:=Z (G (G YH)) eX
lemma n5:V Jy a3 6:=Z (H (H YH)) fY
lemma oa:V Of a3 8:=b8 (F (F Xh)) (F (H Xy)) (I iJ (I (Z (G (H YH)) fY) (I n5 a4))) (E (E ZT))
lemma ob:V BK a3 5:=Z (F (H YH)) eW
lemma oc:V Al a3 6:=b8 (E (H Xb)) (E (H Xy)) (I ob a4) (O (O (G ZU)))
lemma od:V BS a3 6:=Z (E (H YH)) oc
lemma oe:V Dk Bc 5:=Z (G (F YH)) dU
lemma og:V Dm Bc 6:=b8 (F (E Xc)) (G (F Xy)) (I oe a4) (N (O (G ZU)))
lemma oh:V Oj zU 6:=Z (H (F YH)) og
lemma on:V Oo a3 6:=Z (F (F YH)) lz
lemma oo:V Ob a3 10:=j8 (c7 cY (G (G YG)) (t5 [] (b8 (H (F Xh)) (H (H Xy)) (I jS a4) (F (E ZT)))) (c7 b9 (E (E YF)) (t5 [cY] (b8 (H (F Xh)) (H (F Xy)) (I iK (I (b7 4094 iY) (b3 (b7 4094 mv) (b7 4094 oa) (b7 4094 od) oh a4))) (N (G ZU)))) (c7 cZ (F (G YG)) (t5 [b9,cY] (b8 (H (F Xh)) (F (F Xy)) (I mU a4) (O (O (H ZU))))) (c7 cP (H (G YG)) (t5 [cZ,b9,cY] (b8 (H (F Xh)) (E (F Xy)) (I kS (I iI a4)) (N (O (H ZU))))) (c0 (a9 (H (F Xh)) (G (E Xy))) (I iY (b3 mv iJ fj od (b3 on n5 iV mf a4))) (N (H ZU)))))))
lemma oq:V Hv a3 7:=b8 (H (G Xe)) (H (E Xy)) (I ng a4) (O (O (F ZU)))
lemma ot:V HN a3 6:=Z (G (E YH)) lz
lemma ow:V Hm a3 7:=b8 (G (G Xe)) (G (G XA)) (I lA a4) (G (E ZU))
lemma oy:V Iu a3 9:=b8 (G (F Xe)) (H (G XA)) (b3 ma (b8 (F (G Xe)) (E (E Xy)) (I mf a4) (N (F ZU))) (Z (H (E YH)) ow) oq a4) (H (E ZU))
lemma oE:V Kh a3 7:=b8 (F (H Xf)) (G (H XA)) (I (Z (G (G YI)) (b8 (G (F Xb)) (E (G XA)) (I (Z (E (E YH)) (b8 (H (H Xb)) (F (G XA)) a4 (F (E ZU)))) a4) (E (E ZU)))) a4) (O (O (G ZV)))
lemma oF:V OA a3 6:=Z (H (G YI)) mf
lemma oH:V OB a3 7:=Z (F (G YI)) jD
lemma oK:V NV a3 9:=b8 (G (F Xh)) (F (H XA)) (b3 iJ fj oE (b8 (H (E Xe)) (H (H XA)) (I oF a4) (N (O (G ZV)))) (b3 oH (Z (E (G YI)) lz) oc (Z (G (H YI)) mf) a4)) (N (G ZV))
lemma oL:V CE a3 8:=Z (H (H YI)) ma
lemma oN:V HU a3 7:=b8 (G (H Xe)) (E (H XA)) (I (Z (F (H YI)) eW) a4) (O (O (H ZV)))
lemma oO:V OH a3 7:=Z (E (H YI)) oN
lemma oP:V OJ a3 7:=Z (G (F YI)) oN
lemma oQ:V OK a3 6:=Z (H (F YI)) js
lemma oS:V Cx a3 4:=b8 (G (F Xc)) (G (F XA)) a4 (N (O (H ZV)))
lemma oU:V OM a3 9:=b8 (G (E Xh)) (H (F XA)) (b3 oL oO oP oF (b3 jC oQ (Z (F (F YI)) eW) (Z (E (F YI)) oS) a4)) (N (H ZV))
lemma oV:V OQ a3 9:=Z (G (E YI)) oU
lemma oY:V JM a3 7:=b8 (H (G Xf)) (F (F XA)) (I od a4) (O (O (F ZV)))
lemma pa:V Dm a3 5:=b8 (F (E Xc)) (E (F XA)) (I (Z (E (E YI)) oS) a4) (N (O (F ZV)))
lemma pb:V Oj a3 5:=Z (G (G YJ)) pa
lemma pc:V IC a3 7:=b8 (H (F Xe)) (G (E XA)) (I pb a4) (N (F ZV))
lemma pg:V Jb a3 9:=b8 (G (E Xe)) (F (E XA)) (b3 (Z (H (E YI)) ow) (Z (F (E YI)) ow) oY pc (b3 oE (Z (F (G YJ)) (b8 (F (G Xg)) (H (E XA)) (I (Z (H (G YJ)) oc) a4) (O (O (E ZV))))) jE jF a4)) (N (O (E ZV)))
lemma pl:V JX a3 6:=Z (H (H YJ)) fY
lemma po:V Jg a3 8:=Z (E (H YJ)) ma
lemma pv:V Pe a3 10:=Z (E (F YJ)) oo
lemma px:V NA Be 10:=b8 (E (H Xh)) (F (G XB)) (I mG a4) (F (G ZW))
lemma pG:V Mo BL 9:=Z (E (E YJ)) mZ
lemma pR:V Mj JV 9:=b8 (E (E Xh)) (E (F XB)) (I nG a4) (F (E ZW))
lemma pS:V Ml JV 10:=b8 (F (F Xg)) (G (E XB)) (I (Z (F (G YK)) jR) (I pR a4)) (E (E ZW))
lemma pZ:V GS a3 7:=b8 (F (E Xd)) (E (E XB)) (I ng a4) (E (G ZX))
lemma p3:V GX a3 7:=Z (F (H YK)) pZ
lemma p7:V KI a3 6:=Z (H (F YK)) oc
lemma qh:V PQ Bc 11:=Z (G (G YL)) ik
lemma qn:V PZ JV 10:=b8 (G (H Xi)) (E (H XC)) (I ny (b3 (Z (H (G YL)) ip) (Z (F (G YL)) eJ) (Z (E (G YL)) eJ) (Z (G (H YL)) eJ) a4)) (E (F ZX))
lemma qp:V J0 zU 9:=Z (H (H YL)) eX
lemma qu:V Qo Bc 9:=Z (E (H YL)) gZ
lemma qy:V GP a3 6:=Z (F (F YL)) md
lemma qz:V Qv a3 7:=b8 (H (F Xi)) (H (E XC)) (I qy (I jC a4)) (N (O (G ZY)))
lemma qA:V Qz a3 7:=Z (E (F YL)) qz
lemma qC:V QB a3 6:=Z (H (E YL)) md
lemma qG:V Ba AQ 8:=Z (H (G YM)) iw
lemma qI:V QN AQ 9:=b8 (E (F Xi)) (H (G XD)) (I qG (I (Z (F (G YM)) gW) (I gY a4))) (N (H ZY))
lemma qN:V G2 AQ 11:=b8 (E (E Xd)) (F (G XD)) (b3 gZ qI (Z (E (G YM)) eM) (Z (G (H YM)) iw) (b3 (Z (H (H YM)) iw) (Z (F (H YM)) gW) gV gX a4)) (O (O (F ZY)))
lemma q0:V J0 a3 8:=Z (H (E YM)) ma
lemma rb:V Ct zD 8:=Z (H (G YN)) nH
lemma rc:V Rb a3 8:=Z (F (G YN)) lh
lemma re:V Gv a3 5:=Z (G (H YN)) eV
lemma rg:V QN a3 8:=b8 (E (F Xi)) (F (F XD)) (b3 (Z (E (G YN)) md) re (Z (H (H YN)) eV) fl a4) (N (G ZZ))
lemma rh:V Re a3 8:=Z (F (H YN)) rg
lemma ri:V Rg a3 7:=Z (E (H YN)) mk
lemma ro:V Rq a3 9:=Z (H (F YN)) lI
lemma rt:V Qg a3 11:=j8 (c7 b9 (E (E YF)) (t5 [] (b8 (F (H Xi)) (F (F XC)) (I (b8 (G (H Xi)) (H (F XC)) (I qp a4) (H (E ZX))) (I nK a4)) (F (E ZX)))) (c7 cY (G (G YG)) (t5 [b9] (b8 (F (H Xi)) (G (G XD)) (I (b8 (E (H Xi)) (E (F XC)) (I (Z (F (H YL)) iH) a4) (E (E ZX))) (I (Z (G (G YM)) (j8 (c7 cZ (F (E YL)) (c0 (a9 (F (F Xi)) (F (E XC))) (I (b5 (E (E YL)) qu) a4) (N (G ZY))) (c0 (a9 (F (F Xi)) (E (E XC))) (I (Z (G (F YL)) (b8 (G (F Xi)) (G (E XC)) (I iN a4) (O (O (G ZY))))) (I (Z (H (F YL)) iN) (b3 jX (b7 4031 qA) (b7 4031 (Z (G (E YL)) md)) (b7 4031 qC) a4))) (O (O (H ZY))))))) a4)) (N (O (H ZY))))) (c7 cP (H (G YG)) (t5 [cY,b9] (b8 (F (H Xi)) (E (G XD)) (I (Z (E (H YM)) qN) a4) (N (O (F ZY))))) (c7 cZ (F (G YG)) (t5w [cP,cY,b9] (by decide) (b8 (F (H Xi)) (G (H XD)) (I qh a4) (N (F ZY)))) (c7 cU (E (G YG)) (t5 [cZ,cP,cY,b9] (b8 (F (H Xi)) (E (H XD)) (I (Z (H (F YM)) (b8 (E (E Xd)) (H (H XD)) (I (Z (G (F YM)) eM) a4) (G (E ZY)))) (I (Z (E (F YM)) (b8 (G (E Xi)) (F (H XD)) (I (Z (F (F YM)) eX) a4) (H (E ZY)))) a4)) (F (E ZY)))) (c7 dh (G (E YK)) (t5 [cU,cZ,cP,cY,b9] (b8 (F (H Xi)) (G (F XD)) (I qn a4) (E (E ZY)))) (c7 cV (H (H YG)) (t5 [dh,cU,cZ,cP,cY,b9] (b8 (F (H Xi)) (E (F XD)) (I (Z (G (E YM)) eX) (I (b7 4087 (b8 (G (H Xi)) (H (F XD)) (b3 q0 (Z (F (E YM)) lB) (Z (E (E YM)) lB) (Z (G (G YN)) pZ) a4) (O (G ZZ)))) (b3 rb (b7 4087 rc) (b7 4087 rh) (b7 4087 ri) a4))) (O (O (H ZZ))))) (c7 di (H (E YK)) (t5 [cV,dh,cU,cZ,cP,cY,b9] (b8 (F (H Xi)) (F (E XD)) (I (b8 (H (E Xi)) (G (E XD)) (I (Z (G (F YN)) eM) a4) (N (O (H ZZ)))) (I (b8 (F (E Xi)) (H (E XD)) (I jH a4) (N (H ZZ))) a4)) (O (F ZZ)))) (c0 (a9 (F (H Xi)) (E (E XD))) (I ro (b3 po (Z (F (F YN)) ma) q0 rc (b3 rh (Z (E (F YN)) me) ri (Z (G (E YN)) qz) a4))) (N (F ZZ)))))))))))
lemma ru:V BD a3 7:=b8 (E (G Xc)) (G (G XE)) (I eW a4) (O (O (E ZZ)))
lemma ry:V Rv a3 8:=b8 (E (E Xi)) (F (G XE)) (I (Z (H (E YN)) oN) a4) (N (E ZZ))
lemma rA:V Rz a3 8:=Z (F (E YN)) lh
lemma rC:V ER a3 7:=b8 (G (H Xd)) (G (H XE)) (I (Z (E (E YN)) md) a4) (N (G z00))
lemma rH:V QI a3 9:=Z (E (G YO)) (b8 (F (F Xi)) (H (H XE)) (I rA (I (Z (G (G YO)) rC) (b3 (Z (H (G YO)) lB) qA ms (Z (F (G YO)) lz) a4))) (O (O (H z00))))
lemma rJ:V RH a3 7:=Z (G (H YO)) mk
lemma rK:V RI a3 8:=b8 (H (G Xj)) (E (H XE)) (I rJ a4) (N (H z00))
lemma rR:V RZ a3 12:=j8 (c7 cY (G (G YG)) (c0 (a9 (H (H Xj)) (E (F XE))) (I (b8 (F (G Xi)) (H (H XC)) (I (b8 (H (G Xi)) (G (H XC)) (I (Z (F (E YK)) it) (I (Z (E (E YK)) er) a4)) (G (F ZX))) a4) (H (F ZX))) a4) (O (O (E z00)))) (c7 cZ (F (G YG)) (c0 (a9 (H (H Xj)) (G (E XE))) (I (b8 (E (G Xi)) (F (H XC)) (I qh a4) (F (F ZX))) a4) (N (O (E z00)))) (c7 dh (G (E YK)) (c0 (a9 (H (H Xj)) (H (E XE))) (I (b8 (H (H Xi)) (G (F XC)) (I qn a4) (G (E ZX))) a4) (N (E z00))) (c0 (a9 (H (H Xj)) (F (E XE))) (I rt (I (b8 (F (G Xi)) (E (G XE)) (b3 ro (b8 (H (G Xi)) (H (G XE)) (I ru a4) (N (O (E ZZ)))) ry mb a4) (O (G z00))) (b3 (b8 (G (H Xj)) (F (F XE)) (I rH (b3 rc (b8 (G (G Xj)) (F (H XE)) (I oO a4) (N (O (H z00)))) (Z (H (H YO)) rK) (b8 (E (G Xj)) (H (F XE)) (I (b8 (F (G Xj)) (G (F XE)) (I fT a4) (O (O (F z00)))) a4) (N (O (F z00)))) a4)) (N (F z00))) oy (Z (F (H YO)) oy) oU (b3 oV (Z (E (H YO)) oU) oL rc a4)))) (O z01)))))
lemma rV:V R7 a3 6:=Z (E (F YO)) js
lemma rW:V R9 a3 6:=Z (G (E YO)) js
lemma r4:V Sg zI 7:=Z (E (E YO)) dG
lemma sc:V Si zI 6:=Z (G (G YP)) ed
lemma sx:V ED SH 10:=b8 (G (E Xj)) (E (H XF)) (b3 (Z (G (F YP)) ee) (Z (H (F YP)) eh) (Z (E (F YP)) (b8 (F (G Xc)) (F (H XF)) (I (b5 (H (F XO)) ed) (I (b5 (G (E XO)) (Z (F (F YP)) ed)) a4)) (F (H z02)))) (Z (G (E YP)) eZ) a4) (E (H z02))
lemma sN:V Hm SZ 10:=b8 (G (G Xe)) (H (E XF)) (I (Z (G (H YQ)) (b8 (E (G Xb)) (G (E XF)) (I (b5 (E (G YQ)) kz) a4) (G (E z02)))) (b3 (Z (H (H YQ)) (b8 (F (F Xc)) (E (G Xo)) (I (b5 (G (H XU)) dq) a4) (H (E z02)))) (Z (F (H YQ)) gF) (b5 (E (H YQ)) ex) (b5 (E (H YQ)) sc) a4)) (F (E z02))
lemma s3:V DJ BL 6:=Z (G (H YR)) dq
lemma tf:V Ow Be 9:=Z (G (G YS)) it
lemma tj:V KS NR 10:=b8 (E (F Xf)) (G (H XG)) (I (b5 (G (F YG)) ew) (b3 (b5 (G (F YG)) eB) (b5 (G (F YG)) eo) (b5 (G (F YG)) (Z (F (G YS)) ed)) (b5 (G (F YG)) fk) a4)) (H (H z03))
lemma tz:V Hm Ak 8:=b8 (G (G Xe)) (H (F XG)) (I (b7 4031 lA) a4) (F (F z03))
lemma tK:V TS Ak 10:=b8 (F (H Xk)) (E (E XG)) (I mz a4) (N (G z04))
lemma tM:V Bk AQ 9:=b8 (G (G Xc)) (G (G XH)) (I qG (I (Z (E (E YS)) kC) (I (b7 4091 fj) a4))) (O (O (H z04)))
lemma tR:V DL BL 9:=b8 (H (G Xd)) (F (G XH)) (b3 s3 eu (Z (H (G YT)) eJ) (b7 4079 (Z (F (G YT)) eW)) a4) (N (H z04))
lemma tS:V ED Be 9:=Z (E (G YT)) tR
lemma tX:V S2 a3 7:=Z (H (H YT)) fh
lemma tZ:V Md a3 6:=Z (E (H YT)) fY
lemma t6:V TV a3 6:=Z (H (F YT)) fT
lemma t7:V TY a3 10:=j8 (c7 cY (G (G YG)) (t5 [] (b8 (E (H Xk)) (H (G XH)) (I (Z (G (G YT)) tM) a4) (N (O (H z04))))) (c7 cP (H (G YG)) (t5 [cY] (b8 (E (H Xk)) (E (G XH)) (I fm (I tS a4)) (O (F z04)))) (c7 dg (G (H YG)) (t5 [cP,cY] (b8 (E (H Xk)) (G (H XH)) (I (Z (G (H YT)) kQ) a4) (N (F z04)))) (c7 cU (E (G YG)) (t5 [dg,cP,cY] (b8 (E (H Xk)) (H (H XH)) (I tM (I qI a4)) (O (O (E z04))))) (c0 (a9 (E (H Xk)) (F (H XH))) (I nt (b3 fW f1 rg fh (b3 fj tX (Z (F (H YT)) ng) tZ (b3 (Z (G (F YT)) fT) t6 qy qC a4)))) (N (O (E z04))))))))
lemma uA:V CP a3 9:=Z (F (F YT)) mi
lemma uE:V Ax a3 8:=b8 (H (F Xb)) (E (H XH)) (I (Z (E (F YT)) lz) (b3 (Z (G (E YT)) oc) (Z (H (E YT)) lz) js lG a4)) (N (E z04))
lemma uI:V DQ a3 8:=Z (E (E YT)) fV
lemma uK:V Sg a3 6:=Z (G (G YU)) js
lemma uL:V Ji a3 6:=Z (H (G YU)) js
lemma uN:V Ug a3 4:=Z (E (G YU)) oS
lemma uO:V TA a3 9:=b8 (H (G Xk)) (E (F XH)) (I uI (I oP (I uK (b3 uL jt (Z (F (G YU)) eW) uN a4)))) (O (O (H z05)))
lemma uQ:V Uj a3 10:=b8 (H (F Xk)) (G (E XH)) (I (b8 (G (E Xd)) (F (F XH)) (I uI (I f0 a4)) (N (G z05))) (I uO a4)) (N (O (H z05)))
lemma uT:V Un a3 7:=b8 (F (F Xk)) (H (E XH)) (I (Z (G (H YU)) fT) (I (Z (H (H YU)) js) a4)) (N (H z05))
lemma uV:V Lj a3 7:=b8 (G (G Xg)) (F (E XH)) (I nl (I js a4)) (O (O (F z05)))
lemma vp:V UA a3 9:=b8 (E (F Xk)) (G (G XI)) (b3 rg (Z (E (F YU)) mf) rW (Z (G (E YU)) js) a4) (N (F z05))
lemma vz:V TE a3 9:=j8 (c7 cP (H (G YG)) (t5w [] (by decide) (b8 (F (G Xk)) (F (G XI)) (I (Z (G (G YV)) pR) a4) (H (E z05)))) (c0 (a9 (F (G Xk)) (E (G XI))) (I oO (b3 oE tZ fQ fg (b3 (Z (H (G YV)) oS) (Z (F (G YV)) oS) (Z (E (G YV)) oS) uN a4))) (F (E z05))))
lemma vY:V BH a3 7:=Z (F (G YW)) ru
lemma wc:V Iq Kd 10:=j8 (c7 b9 (E (G YW)) (c0 (a9 (E (H Xe)) (G (E Xx))) (I (b5 (G (H YW)) nK) a4) (N z08)) (c0 (a9 (E (H Xe)) (E (G XJ))) (b3 (Z (E (H YW)) kq) (Z (G (F YW)) tz) (b7 4063 po) (Z (H (F YW)) ko) (b3 (b7 4063 (Z (F (F YW)) fY)) (b7 4063 pl) (b7 4063 oF) (b7 4063 uL) a4)) (G z09)))
lemma wx:V KK zU 10:=j8 (c7 cP (F (F YV)) (c0 (a9 (H (F Xf)) (H (E XJ))) (I (b5 (G (G YF)) kM) a4) (N (E z0a))) (c0 (a9 (H (F Xf)) (F (E XJ))) (b3 (b7 4094 lh) (b7 4094 ly) (b7 4094 uE) (b7 4094 od) (b3 (b7 4094 p7) (b7 4094 lc) (b7 4094 fT) (b7 4094 lf) (b3 (b7 4094 lD) dv (Z (H (H YX)) dv) (Z (F (H YX)) eJ) a4))) (G z0b)))
lemma wH:V VV zD 7:=Z (F (E YX)) eQ
lemma wM:V DS zD 5:=Z (F (G YY)) eO
lemma wQ:V DB zD 9:=Z (G (H YY)) fE
lemma wS:V Al AQ 7:=b8 (E (H Xb)) (G (H XK)) (I (b7 4091 ob) a4) (O (H z0c))
lemma wX:V AM zD 8:=Z (H (F YY)) gj
lemma xQ:V TS Be 10:=b8 (F (H Xk)) (E (E XK)) (I kY (I mF a4)) (F (F z0d))
lemma yA:V Wr a3 8:=Z (F (H YZ)) iY
abbrev z24:=l6 c9 g4 WI NQ
abbrev z25:List g7:=[⟨0,Nat.sub WJ (f7 z24),z24⟩]
abbrev z27:=z25.flatMap (fun s=>u9 c9 WH Cr 13 (true,s))
abbrev z28:=Fu c9 g4 WG WH Cr 13
set_option maxHeartbeats 0 in
lemma z29:(z27.take 8).all z28=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z2a:(z27.drop 8).all z28=true:=by decide +kernel
lemma z2b:z27.all z28=true:=Xz z29 z2a
set_option maxHeartbeats 0 in
lemma z26:z25.all (w7 c9 g4 WG WH Cr 14)=true:=Eg c9 g4 WG WH Cr 11 z25 (by decide +kernel) z2b
lemma z23:U c9 NQ 14 NQ:=x4 (a9 (N (E Xl)) (E (H XM))) (I (b7 3582 nx) (b3 (b5 (F (G ZB)) km) (b5 (F (G ZB)) ny) (Z (E (H YG)) dE) (Z (H (F YG)) nA) a4)) z26
abbrev z2d:=l6 c9 g4 WK JV
abbrev z2e:List g7:=[⟨0,Nat.sub WL (f7 z2d),z2d⟩]
abbrev z30:=z2e.flatMap (fun s=>u9 c9 WH He 13 (true,s))
abbrev z31:=Fu c9 g4 WG WH He 13
set_option maxHeartbeats 0 in
lemma z32:(z30.take 3).all z31=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z33:((z30.drop 3).take 5).all z31=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z34:((z30.drop 8).take 4).all z31=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z35:((z30.drop 12).take 6).all z31=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z36:(z30.drop 18).all z31=true:=by decide +kernel
lemma z37:z30.all z31=true:=Xz z32 (y6 z33 (y6 z34 (y6 z35 z36)))
set_option maxHeartbeats 0 in
lemma z2f:z2e.all (w7 c9 g4 WG WH He 14)=true:=Eg c9 g4 WG WH He 11 z2e (by decide +kernel) z37
lemma z2c:U c9 JV 14 JV:=x4 (a9 (N (E Xl)) (O (O (F XM)))) (I (Z (F (F YG)) fs) (b3 ny nF nD nG (b3 (Z (F (E YG)) nH) (b7 3583 lh) (Z (E (E YG)) nH) (b7 3583 mx) a4))) z2f
abbrev z39:=l6 c9 g4 WN WM
abbrev z3a:List g7:=[⟨0,Nat.sub WO (f7 z39),z39⟩]
abbrev z3c:=z3a.flatMap (fun s=>u9 c9 WH He 13 (true,s))
abbrev z3d:=Fu c9 g4 WG WH He 13
set_option maxHeartbeats 0 in
lemma z3e:(z3c.take 1).all z3d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z3f:((z3c.drop 1).take 2).all z3d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z40:((z3c.drop 3).take 2).all z3d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z41:((z3c.drop 5).take 2).all z3d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z42:((z3c.drop 7).take 6).all z3d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z43:(z3c.drop 13).all z3d=true:=by decide +kernel
lemma z44:z3c.all z3d=true:=Xz z3e (y6 z3f (y6 z40 (y6 z41 (y6 z42 z43))))
set_option maxHeartbeats 0 in
lemma z3b:z3a.all (w7 c9 g4 WG WH He 14)=true:=Eg c9 g4 WG WH He 11 z3a (by decide +kernel) z44
lemma z38:U c9 WM 14 WM:=x4 (a9 (N (E Xl)) (N (O (F XM)))) (I (b7 3807 (b8 (G (G Xi)) (E (G XC)) (I (Z (F (F YJ)) (j8 (c7 b9 (E (E YF)) (t5 [] (b8 (F (H Xe)) (F (E Xx)) (I (b8 (E (H Xe)) (G (E Xx)) (I nK a4) (G (H ZT))) (I (b8 (G (F Xh)) (H (E Xx)) (I iK a4) (H (H ZT))) a4)) (F (H ZT)))) (c7 cP (H (G YG)) (t5w [b9] (by decide) iZ) (c7 cU (E (G YG)) (t5 [cP,b9] (b8 (F (H Xe)) (H (G Xy)) (I (Z (F (G YH)) (b8 (G (F Xe)) (E (E Xx)) (I (Z (H (G YH)) iH) a4) (E (H ZT)))) (I (b8 (E (H Xe)) (G (G Xy)) (I jc a4) (G (F ZT))) a4)) (H (F ZT)))) (c7 cW (H (F YJ)) (t5 [cU,cP,b9] (b8 (F (H Xe)) (E (G Xy)) (I (Z (E (G YH)) (b8 (G (F Xe)) (E (E Xx)) (I mZ a4) (F (F ZT)))) (I (b8 (F (G Xf)) (F (G Xy)) (I jR a4) (E (F ZT))) a4)) (G (E ZT)))) (c7 cY (G (G YG)) (t5 [cW,cU,cP,b9] (b8 (F (H Xe)) (G (H Xy)) (I jZ a4) (H (E ZT)))) (c0 (a9 (F (H Xe)) (G (G XB))) (I oo (I (b8 (E (F Xh)) (F (E Xy)) (b3 fj (Z (E (F YH)) oq) jF ot a4) (N (O (F ZU)))) (I (Z (F (E YH)) oy) (b3 oK oV pg (b8 (F (F Xe)) (E (E XA)) (I (Z (E (G YJ)) mk) (I pc (I oH (b3 on (Z (G (H YJ)) lz) pl (Z (F (H YJ)) md) a4)))) (N (E ZV))) (b3 po iJ oY (Z (G (F YJ)) mk) a4))))) (G (G ZW)))))))))) (I (j8 (c7 b9 (E (E YF)) (t5 [] (b8 (H (E Xh)) (H (G XB)) (I (b7 4094 pv) a4) (H (G ZW)))) (c7 cP (H (G YG)) (t5 [b9] (b8 (H (E Xh)) (G (H XB)) (I px (I (b8 (F (F Xg)) (E (G XB)) (I (Z (G (E YJ)) kS) a4) (E (G ZW))) a4)) (G (H ZW)))) (c7 cU (E (G YG)) (t5 [cP,b9] (b8 (H (E Xh)) (F (H XB)) (I (Z (H (E YJ)) px) (I (b8 (F (E Xh)) (H (H XB)) (I (Z (F (E YJ)) jc) a4) (H (H ZW))) a4)) (F (H ZW)))) (c7 cW (H (F YJ)) (t5 [cU,cP,b9] (b8 (H (E Xh)) (G (H XB)) (I (b8 (E (H Xh)) (F (G XB)) (I pG a4) (E (H ZW))) (I (b8 (F (F Xg)) (E (G XB)) (I (Z (G (G YK)) jR) a4) (G (F ZW))) a4)) (H (F ZW)))) (c7 cZ (F (G YG)) (t5 [cW,cU,cP,b9] (b8 (H (E Xh)) (G (F XB)) (I (b8 (E (H Xh)) (E (H XB)) (I (Z (H (G YK)) eX) (b3 (b7 3967 np) oe eS gK a4)) (F (F ZW))) a4) (E (F ZW)))) (c7 dg (G (H YG)) (t5 [cZ,cW,cU,cP,b9] (b8 (H (E Xh)) (F (F XB)) (I (b8 (F (F Xg)) (H (F XB)) (I ll a4) (G (E ZW))) a4) (H (E ZW)))) (c7 dh (G (E YK)) (t5 [dg,cZ,cW,cU,cP,b9] (b8 (H (E Xh)) (F (F XB)) (I pS a4) (G (G ZX)))) (c7 di (H (E YK)) (t5 [dh,dg,cZ,cW,cU,cP,b9] (b8 (H (E Xh)) (F (E XB)) (I (b8 (F (E Xh)) (H (E XB)) (I (Z (E (G YK)) jc) (I (Z (G (H YK)) nF) a4)) (H (G ZX))) a4) (F (G ZX)))) (c0 (a9 (H (E Xh)) (F (G XC))) (I pv (I nj (b3 (b8 (F (E Xh)) (G (G XC)) (b3 (Z (H (H YK)) iY) p3 (Z (E (H YK)) fY) (Z (G (F YK)) md) a4) (G (H ZX))) f0 f1 (b8 (E (E Xh)) (H (G XC)) (I p7 a4) (H (H ZX))) (b3 (Z (F (F YK)) lB) (Z (E (F YK)) lB) mh mm a4)))) (F (H ZX)))))))))))) a4)) (E (H ZX)))) (b3 (b7 3807 rR) (b5 (E (G ZB)) (Z (H (E YO)) (b8 (F (H Xj)) (E (E XE)) (I (Z (G (F YO)) kY) (b3 (Z (H (F YO)) dG) (Z (F (F YO)) dG) (b7 4031 rV) (b7 4031 rW) a4)) (N z01)))) (b5 (E (G ZB)) (b8 (E (H Xj)) (G (G XF)) (b3 it (Z (F (E YO)) dG) r4 sc a4) (G (G z02)))) (b5 (E (G ZB)) (b8 (G (F Xj)) (H (G XF)) (b3 kV (Z (H (G YP)) iP) r4 (b7 3839 (Z (F (G YP)) eW)) a4) (H (G z02)))) (b3 (b5 (E (G ZB)) (b8 (F (F Xj)) (E (G XF)) (b3 fR (Z (E (G YP)) dG) (Z (G (H YP)) ks) (Z (F (H YP)) (b8 (H (F Xj)) (F (G XF)) (I (Z (H (H YP)) eT) a4) (F (G z02)))) a4) (E (G z02)))) (b5 (E (G ZB)) (b8 (E (F Xj)) (G (H XF)) (I ez a4) (G (H z02)))) (b5 (E (G ZB)) (b8 (G (E Xc)) (H (H XF)) (I ez a4) (H (H z02)))) (b5 (E (G ZB)) (Z (E (H YP)) la)) a4))) z3b
abbrev z59:=l6 c9 g4 WP Ak
abbrev z5a:List g7:=[⟨0,Nat.sub WQ (f7 z59),z59⟩]
abbrev z5c:=z5a.flatMap (fun s=>u9 c9 WH CC 13 (true,s))
abbrev z5d:=Fu c9 g4 WG WH CC 13
set_option maxHeartbeats 0 in
lemma z5e:(z5c.take 3).all z5d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z5f:((z5c.drop 3).take 3).all z5d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z60:((z5c.drop 6).take 2).all z5d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z61:((z5c.drop 8).take 11).all z5d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z62:(z5c.drop 19).all z5d=true:=by decide +kernel
lemma z63:z5c.all z5d=true:=Xz z5e (y6 z5f (y6 z60 (y6 z61 z62)))
set_option maxHeartbeats 0 in
lemma z5b:z5a.all (w7 c9 g4 WG WH CC 14)=true:=Eg c9 g4 WG WH CC 11 z5a (by decide +kernel) z63
lemma z58:U c9 Ak 14 Ak:=x4 (a9 (N (E Xl)) (N (F XM))) (I (b8 (E (G Xk)) (G (F XG)) (I (b8 (F (G Xk)) (E (H XG)) (b3 (Z (G (F YS)) ez) (Z (H (F YS)) iS) (Z (F (F YS)) iS) kt a4) (G (F z03))) a4) (H (F z03))) (I (b8 (G (H Xk)) (E (F XG)) (I (b8 (G (E Xd)) (F (F XG)) (I tz (b3 (Z (E (F YS)) ed) fp (Z (G (E YS)) (b8 (G (G Xd)) (G (E Xo)) (I (b7 3839 eV) a4) (E (F z03)))) (b7 4031 (Z (H (E YS)) eV)) a4)) (G (E z03))) a4) (H (E z03))) (I (b8 (H (H Xk)) (G (E XG)) (I kQ a4) (F (E z03))) (b3 (b7 4031 oo) (Z (F (E YS)) (b8 (G (F Xe)) (H (E XG)) (I tf a4) (E (E z03)))) (b8 (G (E Xe)) (F (E XG)) (I jY a4) (O (G z04))) tK a4)))) z5b
abbrev z65:=l6 c9 g4 WR Kd
abbrev z66:List g7:=[⟨0,Nat.sub WS (f7 z65),z65⟩]
abbrev z68:=z66.flatMap (fun s=>u9 c9 WH No 13 (true,s))
abbrev z69:=Fu c9 g4 WG WH No 13
set_option maxHeartbeats 0 in
lemma z6a:(z68.take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6b:((z68.drop 1).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6c:((z68.drop 2).take 3).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6d:((z68.drop 5).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6e:((z68.drop 6).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6f:((z68.drop 7).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z70:((z68.drop 8).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z71:((z68.drop 9).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z72:((z68.drop 10).take 5).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z73:((z68.drop 15).take 2).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z74:((z68.drop 17).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z75:((z68.drop 18).take 3).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z76:((z68.drop 21).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z77:((z68.drop 22).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z78:((z68.drop 23).take 1).all z69=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z79:(z68.drop 24).all z69=true:=by decide +kernel
lemma z7a:z68.all z69=true:=Xz z6a (y6 z6b (y6 z6c (y6 z6d (y6 z6e (y6 z6f (y6 z70 (y6 z71 (y6 z72 (y6 z73 (y6 z74 (y6 z75 (y6 z76 (y6 z77 (y6 z78 z79))))))))))))))
set_option maxHeartbeats 0 in
lemma z67:z66.all (w7 c9 g4 WG WH No 14)=true:=Eg c9 g4 WG WH No 11 z66 (by decide +kernel) z7a
lemma z64:U c9 Kd 14 Kd:=x4 (a9 (N (E Xl)) (G (E XM))) (I (b7 4063 (b8 (G (E Xk)) (H (H XI)) (I (b8 (H (H Xd)) (G (F XH)) (I t7 (b3 uA oL mx uE (b3 iJ fX rC (Z (F (E YT)) mk) a4))) (O (O (G z05)))) (I (b8 (G (F Xk)) (H (F XH)) (I uA (I oU a4)) (N (O (G z05)))) (b3 uQ (b8 (F (H Xj)) (E (E XH)) (I nt (b3 qz qA uT (Z (F (H YU)) uT) (b3 (Z (E (H YU)) uV) (Z (G (F YU)) uV) (Z (H (F YU)) lH) (Z (F (F YU)) lH) a4))) (N (O (F z05)))) vp oK (b3 (Z (H (E YU)) oK) oU (b8 (H (E Xj)) (H (G XI)) (I fW (I rV (b3 oQ uK (Z (F (E YU)) eW) (Z (E (E YU)) oS) a4))) (G (E z05))) vz (b3 (b8 (G (G Xc)) (G (H XI)) (I fh (I fj a4)) (E (E z05))) f1 mx uE a4))))) (O (O (G z06))))) (b3 (j8 (c7 b9 (E (G YW)) (c0 (a9 (F (E Xk)) (G (G XJ))) (I (b5 (G (H YW)) (j8 (c7 cP (F (F YV)) (c0 (a9 (G (E Xe)) (F (E XG))) (I (b5 (G (G YF)) (b8 (H (G Xf)) (F (H XI)) (I eB a4) (N (O (G z06))))) a4) (N (O (F z06)))) (c0 (a9 (G (E Xe)) (G (E XI))) (b3 (Z (H (H YV)) (b8 (G (G Xe)) (E (H XI)) (I (Z (G (H YV)) fz) a4) (N (G z06)))) jo (b8 (H (G Xf)) (G (F XI)) (I (b7 4094 od) a4) (O (O (H z06)))) (b8 (F (H Xf)) (F (F XI)) (I (Z (F (H YV)) (b8 (G (F Xb)) (H (F XI)) (I dD a4) (N (O (H z06))))) a4) (N (H z06))) (b3 (Z (G (F YV)) (b8 (G (G Xe)) (E (F XI)) (I (b7 3583 fZ) (I (b7 3583 (Z (E (H YV)) eV)) a4)) (O (O (F z06))))) (b7 4094 od) oh (b7 4094 (Z (H (F YV)) lz)) a4)) (N (F z06)))))) a4) (N (O z07))) (c7 cP (H (H YW)) (c0 (a9 (F (E Xk)) (H (G XJ))) (I (b5 (F (H YW)) eH) a4) (N z07)) (c0 (a9 (F (E Xk)) (F (G XJ))) (I (b7 4063 pg) (I (b7 4063 vz) (I (b7 4063 (j8 (c7 b9 (E (E YF)) (c0 (a9 (H (E Xk)) (H (E XI))) (I jo a4) (O (O (E z06)))) (c7 cV (H (H YG)) (c0 (a9 (H (E Xk)) (F (E XI))) (I (Z (E (F YV)) fz) (I (Z (G (E YV)) fz) a4)) (N (O (E z06)))) (c7 cZ (F (G YG)) (c0 (a9 (H (E Xk)) (H (E XI))) (I (Z (H (E YV)) jo) a4) (N (E z06))) (c0 (a9 (H (E Xk)) (E (E XI))) (b3 pc pb (Z (F (E YV)) pa) (Z (E (E YV)) pa) a4) (O (O z07)))))))) (b3 (Z (G (G YW)) tz) (Z (H (G YW)) tz) (b7 4063 ru) (b7 4063 vY) a4)))) (O z08))))) (Z (E (F YW)) wc) (Z (G (E YW)) wc) (Z (H (G YX)) (j8 (c7 b9 (G (G YX)) (c0 (a9 (E (E Xd)) (F (H XJ))) (I (b8 (E (E Xk)) (H (H XJ)) (I (b7 4078 (Z (H (E YW)) (b8 (F (E Xb)) (G (H XJ)) a4 (H z09)))) a4) (F z09)) a4) (E z09)) (c0 (a9 (E (E Xd)) (E (H XJ))) (I (b7 4079 rg) (b3 (Z (F (E YW)) ko) (Z (E (E YW)) ko) (b7 4079 lG) (b7 4079 re) a4)) (G z0a))))) (b3 (b7 4063 (b8 (N (O (H Xl))) (E (F XJ)) (I (b8 (O (O (H Xl))) (F (F XJ)) (I (b8 (N (G Xl)) (H (F XJ)) (I uI (I oa (b3 lB (Z (F (G YX)) mr) (b8 (O (G Xl)) (G (F XJ)) (I lZ a4) (O (H z0a))) lZ a4))) (N (H z0a))) (b3 uO oa rK (Z (E (G YX)) ry) a4)) (O (F z0a))) (I uQ a4)) (N (F z0a)))) (b7 4063 ro) (b7 4063 rH) (b7 4063 (b8 (G (F Xj)) (G (E XJ)) (b3 fV vY rJ ot a4) (O (E z0a)))) (b3 (b7 4063 vp) (b7 4063 rA) kq (Z (G (H YX)) kq) a4)))) z67
abbrev z7c:=l6 c9 g4 WT BL
abbrev z7d:List g7:=[⟨0,Nat.sub WU (f7 z7c),z7c⟩]
abbrev z7f:=z7d.flatMap (fun s=>u9 c9 WH CC 13 (true,s))
abbrev z80:=Fu c9 g4 WG WH CC 13
set_option maxHeartbeats 0 in
lemma z81:(z7f.take 6).all z80=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z82:((z7f.drop 6).take 1).all z80=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z83:(z7f.drop 7).all z80=true:=by decide +kernel
lemma z84:z7f.all z80=true:=Xz z81 (y6 z82 z83)
set_option maxHeartbeats 0 in
lemma z7e:z7d.all (w7 c9 g4 WG WH CC 14)=true:=Eg c9 g4 WG WH CC 11 z7d (by decide +kernel) z84
lemma z7b:U c9 BL 14 BL:=x4 (a9 (N (E Xl)) (H (E XM))) (I (Z (E (H YX)) wx) (I pG (I tR (b3 (Z (G (F YX)) kV) (b8 (G (G Xc)) (E (E XJ)) (I (Z (H (F YX)) ko) (b3 (Z (F (F YX)) dq) eu (b7 4079 tZ) (b7 4079 t6) a4)) (H z0b)) (Z (E (F YX)) ji) (b8 (N (H Xl)) (G (G XK)) (I ev a4) (F z0b)) a4)))) z7e
abbrev z89:=l6 c9 g4 WV zU
abbrev z8a:List g7:=[⟨0,Nat.sub WX (f7 z89),z89⟩]
abbrev z8c:=z8a.flatMap (fun s=>u9 c9 WH WW 13 (true,s))
abbrev z8d:=Fu c9 g4 WG WH WW 13
set_option maxHeartbeats 0 in
lemma z8e:(z8c.take 2).all z8d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z8f:((z8c.drop 2).take 5).all z8d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z90:((z8c.drop 7).take 7).all z8d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z91:((z8c.drop 14).take 6).all z8d=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z92:(z8c.drop 20).all z8d=true:=by decide +kernel
lemma z93:z8c.all z8d=true:=Xz z8e (y6 z8f (y6 z90 (y6 z91 z92)))
set_option maxHeartbeats 0 in
lemma z8b:z8a.all (w7 c9 g4 WG WH WW 14)=true:=Eg c9 g4 WG WH WW 11 z8a (by decide +kernel) z93
lemma z88:U c9 zU 14 zU:=x4 (a9 (N (E Xl)) (F (E XM))) (I (b7 4094 nx) (I wx (I iK (b3 (Z (H (G YZ)) iK) nK qp (b7 4094 ro) (b3 (b7 4094 oL) (b7 4094 lh) (b7 4094 mv) (b7 4094 mx) (b3 (b7 4094 ly) (b7 4094 uE) (b7 4094 f0) (b7 4094 oa) a4)))))) z8b
abbrev z95:=l6 c9 g4 WY a3
abbrev z96:List g7:=[⟨0,Nat.sub Xa (f7 z95),z95⟩]
abbrev z98:=z96.flatMap (fun s=>u9 c9 WH WZ 13 (true,s))
abbrev z99:=Fu c9 g4 WG WH WZ 13
set_option maxHeartbeats 0 in
lemma z9a:(z98.take 2).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9b:((z98.drop 2).take 1).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9c:((z98.drop 3).take 6).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9d:((z98.drop 9).take 5).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9e:((z98.drop 14).take 2).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9f:((z98.drop 16).take 3).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za1:((z98.drop 19).take 10).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za2:((z98.drop 29).take 6).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za3:((z98.drop 35).take 7).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za4:((z98.drop 42).take 5).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za5:((z98.drop 47).take 1).all z99=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma za6:(z98.drop 48).all z99=true:=by decide +kernel
lemma za7:z98.all z99=true:=Xz z9a (y6 z9b (y6 z9c (y6 z9d (y6 z9e (y6 z9f (y6 za1 (y6 za2 (y6 za3 (y6 za4 (y6 za5 za6))))))))))
set_option maxHeartbeats 0 in
lemma z97:z96.all (w7 c9 g4 WG WH WZ 14)=true:=Eg c9 g4 WG WH WZ 11 z96 (by decide +kernel) za7
lemma z94:U c9 a3 14 a3:=x4 (a9 (N (E Xl)) (E (E XM))) (I rR (b3 nx (j8 (c7 cY (G (G YG)) (t5 [] (b8 (O (O (E Xl))) (F (F XK)) (I tK a4) (H (G z0d)))) (c7 dg (G (H YG)) (t5 [cY] (b8 (O (O (E Xl))) (F (F XK)) (I (b8 (F (H Xk)) (E (E XG)) (I kZ a4) (F (G z0d))) a4) (E (G z0d)))) (c7 dh (G (E YK)) (t5 [dg,cY] (b8 (O (O (E Xl))) (F (F XK)) (I (b8 (F (H Xk)) (E (F XK)) (I nF a4) (G (H z0d))) a4) (H (H z0d)))) (c7 di (H (E YK)) (t5 [dh,dg,cY] (b8 (O (O (E Xl))) (F (F XK)) (I (Z (E (G YZ)) (b8 (F (H Xk)) (G (E XK)) (I (Z (F (G YZ)) eM) a4) (F (H z0d)))) a4) (E (H z0d)))) (c7 dj (G (F YZ)) (t5 [di,dh,dg,cY] (b8 (O (O (E Xl))) (F (E XK)) (I (b8 (N (O (E Xl))) (H (E XK)) (I fo a4) (G (F z0d))) a4) (H (F z0d)))) (c7 cP (H (G YG)) (t5 [dj,di,dh,dg,cY] (b8 (O (O (E Xl))) (H (G XL)) (I xQ (I (b8 (H (H Xk)) (G (G XL)) (I kY (I tS a4)) (E (F z0d))) a4)) (G (E z0d)))) (c7 cU (E (G YG)) (t5 [cP,dj,di,dh,dg,cY] (b8 (O (O (E Xl))) (E (G XL)) (I (Z (G (H YZ)) xQ) (I (b8 (N (O (E Xl))) (F (G XL)) (I (Z (H (H YZ)) jc) (I tM a4)) (H (E z0d))) a4)) (F (E z0d)))) (c7 cV (H (H YG)) (t5 [cU,cP,dj,di,dh,dg,cY] (b8 (O (O (E Xl))) (E (G XL)) (I (b8 (F (H Xk)) (G (H XL)) (I ia a4) (E (E z0d))) (I (b8 (N (O (E Xl))) (F (H XL)) (I (b8 (G (G Xc)) (H (H XL)) (I wX a4) (G (G z0e))) (I gj a4)) (H (G z0e))) a4)) (F (G z0e)))) (c0 (a9 (O (O (E Xl))) (E (H XL))) (I t7 (I nr (b3 yA tX (Z (E (H YZ)) ni) ms a4))) (E (G z0e)))))))))))) rt (j8 (c7 b9 (E (E YF)) (t5 [] (b8 (F (F Xf)) (G (F XL)) (I wx a4) (G (H z0e)))) (c7 cY (G (G YG)) (t5 [b9] (b8 (F (F Xf)) (H (F XL)) (I kR a4) (H (H z0e)))) (c7 cP (H (G YG)) (t5w [cY,b9] (by decide) kL) (c7 cZ (F (G YG)) (t5 [cP,cY,b9] (b8 (F (F Xf)) (G (E XL)) (I (b8 (H (G Xg)) (E (F XL)) (b3 mS (b8 (F (E Xf)) (F (F XL)) (I (Z (H (F YZ)) fz) a4) (F (H z0e))) (b7 3967 nr) (b7 3967 lh) a4) (E (H z0e))) a4) (G (F z0e)))) (c7 cU (E (G YG)) (t5 [cZ,cP,cY,b9] (b8 (F (F Xf)) (F (E XL)) (I (b8 (H (H Xk)) (H (E XL)) (I fL (b3 fH (Z (F (F YZ)) dq) (b7 4091 (Z (E (F YZ)) lz)) (b7 4091 nm) a4)) (H (F z0e))) a4) (F (F z0e)))) (c7 dg (G (H YG)) (t5w [cU,cZ,cP,cY,b9] (by decide) lp) (c7 cV (H (H YG)) (t5 [dg,cU,cZ,cP,cY,b9] (b8 (F (F Xf)) (N (O (G XM))) (I (b8 (H (G Xg)) (E (E XL)) (I fE a4) (E (F z0e))) (I (b8 (F (F Xb)) (O (O (G XM))) (I wQ a4) (G (E z0e))) a4)) (H (E z0e)))) (c7 dh (G (E YK)) (t5 [cV,dg,cU,cZ,cP,cY,b9] (b8 (F (F Xf)) (N (G XM)) (I pS a4) (F (E z0e)))) (c0 (a9 (F (F Xf)) (H (H XM))) (b3 lh ly uE fh (b3 ow (Z (H (E YZ)) (b8 (E (E Xe)) (G (H XM)) (I (Z (G (E YZ)) lz) a4) (E (E z0e)))) lF (Z (F (E YZ)) mm) a4)) (O z0f))))))))))) (b3 oo t7 pv ro (b3 ma oL lh mx (b3 nt mw ly uE (b3 fW iY yA (b8 (G (E Xc)) (F (H XM)) (I iJ (I fj a4)) (N z0f)) a4)))))) z97
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 WG WH 0 0 14 []=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:(u7 WH 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I (i1 h9 i2 (E (E YZ)) du) (I (i1 h9 i2 (G (G ZA)) (b8 (F (F Xb)) (F (F Xm)) (I (b8 (H (F Xb)) (H (F Xm)) (b3 (Z (F (H XN)) (b8 (F (H Xb)) (F (H Xm)) (I (b5 (E (G XN)) dw) a4) (F (H ZD)))) (Z (H (F XN)) (b8 (E (H Xb)) (E (H Xm)) (I (b5 (G (F XN)) dz) a4) (E (H ZD)))) (Z (E (F XN)) dE) (b5 (H (E XN)) (Z (G (E XN)) dG)) a4) (F (F ZD))) a4) (E (F ZD)))) (I (i1 h9 i2 (H (G ZA)) (b8 (G (G Xc)) (H (G Xn)) (b3 (Z (E (E XN)) dP) (Z (F (G XO)) dS) (Z (H (H XO)) dW) (Z (G (F XO)) ea) a4) (F (G ZE)))) (I (i1 h9 i2 (F (G ZA)) (b8 (G (G Xc)) (H (H Xn)) (b3 (Z (F (F XO)) ee) (Z (H (E XO)) eh) dS ej a4) (F (H ZE)))) (I (i1 h9 i2 (E (G ZA)) (b5 (G (F YG)) eH)) (I (i1 h9 i2 (G (H ZA)) (b8 (E (F Xc)) (H (H Xo)) (b3 (b5 (E (F XQ)) eN) (b5 (E (F XQ)) eY) (Z (G (F XQ)) eZ) (Z (F (F XQ)) fb) a4) (G (F ZF)))) (I (i1 h9 i2 (H (H ZA)) (b8 (H (H Xd)) (G (H Xp)) (I fo (I (Z (F (H XR)) fs) (I (Z (E (H XR)) fs) (b3 (Z (F (E XR)) fE) (Z (E (G XS)) fL) (Z (E (H XS)) fR) eN (b3 eY (b7 2047 fW) (b7 2047 f1) (Z (F (E XS)) ga) a4))))) (O (O (E ZG))))) (I (i1 h9 i2 (F (H ZA)) (Z (E (E XS)) du)) (I (i1 h9 i2 (E (H ZA)) (Z (G (F XT)) (b8 (F (H Xd)) (E (H Xp)) (b3 (Z (H (G XT)) gg) (b5 (F (H XT)) (Z (E (G XT)) gj)) (b5 (E (H XT)) (Z (G (H XT)) dq)) (b5 (E (H XT)) (Z (H (H XT)) dq)) a4) (G (G ZH))))) (I (i1 h9 i2 (G (F ZA)) (Z (H (E XT)) (b8 (G (F Xd)) (H (F Xp)) (b3 gu ej (Z (E (F XT)) fb) (Z (G (E XT)) ea) a4) (F (G ZH))))) (I (i1 h9 i2 (H (F ZA)) (b8 (G (H Xd)) (H (E Xp)) (I (Z (H (G XU)) (b8 (H (F Xd)) (F (F Xp)) (I (b5 (E (E XT)) eI) (I (b5 (G (G XU)) (Z (F (E XT)) dq)) a4)) (E (G ZH)))) (b3 (Z (F (G XU)) gC) (Z (E (G XU)) gC) (Z (F (H XU)) gF) (Z (E (H XU)) gF) a4)) (F (H ZH)))) (I (i1 h9 i2 (F (F ZA)) (Z (E (E XU)) (b8 (G (H Xb)) (G (G Xq)) (I gQ a4) (H (F ZH))))) (I (i1 h9 i2 (E (F ZA)) (b8 (G (E Xd)) (E (G Xq)) (b3 (b5 (G (F XV)) hE) (Z (H (H XV)) dS) (Z (F (H XV)) dS) (Z (E (H XV)) eZ) a4) (H (E ZH)))) (I (i1 h9 i2 (G (E ZA)) ik) (I (i1 h9 i2 (H (E ZA)) (j8 (c7 cP (E (F Ya)) (t5 [] (b5 (G (E Ya)) (Z (E (F XX)) iZ))) (c7 di (H (E Ya)) (t5 [cP] (b5 (F (E Ya)) (Z (F (H XZ)) (j8 (c7 cY (E (G XW)) (c0 (a9 (F (H Xe)) (E (G Xs))) (I (b5 (G (H XW)) (b8 (E (H Xe)) (F (H Xr)) (I (Z (H (E XX)) jc) (I je a4)) (N (G ZK)))) a4) (O (E ZL))) (c7 cZ (G (H XZ)) (c0 (a9 (F (H Xe)) (G (H Xs))) (I (b5 (H (H XZ)) (Z (H (G XY)) (b8 (G (F Xe)) (H (F Xr)) (I (b8 (F (G Xe)) (E (H Xr)) (I (Z (E (E XX)) gj) a4) (O (O (H ZK)))) (I (Z (G (G XY)) ji) a4)) (N (H ZK))))) a4) (N (E ZL))) (c0 (a9 (F (H Xe)) (H (H Xs))) (I (b8 (F (F Xe)) (G (E Xr)) (b3 jm jp (Z (H (H XY)) ed) (b7 3071 jt) a4) (N (F ZK))) (I (b8 (G (E Xe)) (G (G Xs)) (I (Z (H (F XY)) jw) (I (Z (F (F XY)) jw) (b3 jp (Z (G (E XY)) jA) (b7 3071 jE) (b7 3071 jF) a4))) (G ZL)) (b3 je jm jH (Z (H (G XZ)) eX) (b3 (b8 (H (E Xe)) (H (G Xs)) (I hU (I jJ a4)) (H ZL)) hU jL (Z (E (G XZ)) jL) a4)))) ZM))))))) (c7 b9 (E (E Ya)) (c0 (a9 (E (H Xf)) (H (G Xt))) (I (b5 (G (G YA)) (Z (F (E XZ)) jZ)) a4) (G (E ZN))) (c7 cU (H (G YA)) (c0 (a9 (E (H Xf)) (F (G Xt))) (I (b5 (F (G YA)) (Z (G (H Ya)) (b8 (G (H Xf)) (G (E Xs)) (I (Z (E (G Ya)) kf) a4) (E (H ZN))))) a4) (H (E ZN))) (c0 (a9 (E (H Xf)) (E (G Xt))) (I (b5 (E (G YA)) (Z (H (H Ya)) iy)) (b3 (b5 (E (G YA)) km) (Z (E (H Ya)) dm) (b5 (G (H YA)) (Z (H (F Ya)) kq)) (b5 (E (G YA)) (Z (F (F Ya)) kt)) a4)) (F (E ZN))))))))) (I (i1 h9 i2 (F (E ZA)) (j8 (c7 cP (H (F YC)) (t5 [] (b5 (F (F YC)) kL)) (c7 dg (E (F YC)) (t5 [cP] (b5 (G (E YC)) lp)) (c7 b9 (H (E YC)) (c0 (a9 (F (F Xf)) (E (G Xv))) (I (b5 (F (E YC)) lr) a4) (G (G ZQ))) (c7 cU (E (E YC)) (c0 (a9 (F (F Xf)) (E (G Xv))) (I (b5 (G (G YD)) lr) a4) (H (G ZQ))) (c0 (a9 (F (F Xf)) (G (H Xv))) (I (Z (E (E YB)) (b8 (E (H Xb)) (E (F Xu)) (I (b5 (F (E YB)) eu) a4) (G (F ZP)))) (b3 (Z (G (G YC)) dE) (Z (H (G YC)) gC) (b7 3567 lI) (b5 (H (G YD)) (Z (G (F YC)) lK)) a4)) (F (G ZQ))))))))) (I (i1 h9 i2 (E (E ZA)) (b8 (F (F Xg)) (F (H Xv)) (I (Z (H (H YD)) (b8 (H (F Xg)) (H (H Xv)) (I (Z (F (G YD)) gg) (I (Z (E (G YD)) ea) (I (Z (G (H YD)) ea) a4))) (E (G ZQ)))) a4) (G (H ZQ)))) (I (i1 h9 i2 (G (G ZB)) (Z (F (H YD)) kf)) (I (i1 h9 i2 (H (G ZB)) (b8 (E (F Xg)) (E (H Xv)) (b3 (Z (E (H YD)) ee) (Z (G (F YD)) ee) (Z (H (F YD)) dW) (Z (F (F YD)) kd) a4) (H (H ZQ)))) (I z23 (I z2c (I z38 (I (i1 h9 i2 (G (H ZB)) (b8 (H (E Xj)) (G (F XF)) (I sx a4) (G (F z02)))) (I (i1 h9 i2 (H (H ZB)) (b8 (G (E Xh)) (E (F XF)) (I (Z (F (G YQ)) (b8 (F (E Xj)) (F (F XF)) (b3 (Z (H (E YP)) (b8 (E (F Xb)) (H (F XF)) (I (b5 (E (H XQ)) gi) a4) (H (F z02)))) (Z (F (E YP)) eZ) (Z (E (E YP)) eZ) (b5 (H (G YQ)) (Z (G (G YQ)) fz)) a4) (F (F z02)))) a4) (E (F z02)))) (I (i1 h9 i2 (F (H ZB)) sN) (I (i1 h9 i2 (E (H ZB)) (b5 (E (G YQ)) eH)) (I (i1 h9 i2 (G (F ZB)) (Z (G (E YQ)) (b8 (F (H Xd)) (F (E XF)) (b3 (Z (G (F YQ)) nA) (Z (H (F YQ)) dE) (Z (F (F YQ)) dm) (b5 (E (F YQ)) lk) a4) (E (E z02))))) (I (i1 h9 i2 (H (F ZB)) lp) (I (i1 h9 i2 (F (F ZB)) (Z (H (G YR)) (b8 (F (F Xi)) (E (E XF)) (b3 (b5 (G (G YR)) qu) (Z (H (E YQ)) eZ) (Z (F (E YQ)) eZ) (Z (E (E YQ)) eZ) a4) (G (G z03))))) (I (i1 h9 i2 (E (F ZB)) (Z (H (F YR)) (b8 (E (F Xh)) (H (G XG)) (I (b8 (E (E Xj)) (G (G XG)) (I (Z (F (G YR)) dP) (b3 (b5 (E (H YR)) (Z (E (G YR)) gj)) (b5 (G (F YR)) s3) (b5 (E (H YR)) (Z (H (H YR)) dq)) (b5 (G (F YR)) (Z (F (H YR)) eO)) a4)) (H (G z03))) a4) (F (G z03))))) (I (i1 h9 i2 (G (E ZB)) (Z (F (E YR)) (b8 (E (F Xi)) (F (G XG)) (I (Z (F (F YR)) gL) (I (b5 (H (E YR)) ic) (b3 (b5 (H (E YR)) (Z (E (F YR)) fw)) (b5 (H (E YR)) ig) (b5 (H (E YR)) ij) (b5 (H (E YR)) (Z (G (E YR)) dq)) a4))) (E (G z03))))) (I (i1 h9 i2 (H (E ZB)) (Z (E (E YR)) gQ)) (I (i1 h9 i2 (F (E ZB)) (b5 (E (E XT)) eH)) (I (i1 h9 i2 (E (E ZB)) (b5 (H (F XQ)) qh)) (I (i1 h9 i2 (O (G ZC)) qh) (I (i1 h9 i2 (N (G ZC)) (Z (H (G YS)) (b8 (G (F Xe)) (E (G XG)) (I (b5 (E (G YQ)) tf) (b3 (b5 (E (G YQ)) iy) (b5 (E (G YQ)) iD) (b5 (E (G YQ)) iH) (b5 (E (G YQ)) eF) a4)) (G (H z03))))) (I (i1 h9 i2 (O (O (H ZC))) (Z (E (G YS)) tj)) (I (i1 h9 i2 (N (O (H ZC))) (Z (H (H YS)) (b8 (G (G Xk)) (H (H XG)) (I (Z (G (H YS)) sN) a4) (F (H z03))))) (I (i1 h9 i2 (N (H ZC)) (b8 (H (G Xk)) (F (H XG)) (I (Z (F (H YS)) sx) a4) (E (H z03)))) (I (i1 h9 i2 (O (F ZC)) (b5 (H (F XO)) eH)) (I (i1 h9 i2 (N (F ZC)) (Z (E (H YS)) tj)) (I z58 (I z64 (I z7b (I (i1 h9 i2 (O (O (E ZC))) (j8 (c7 b9 (H (E YY)) (c0 (a9 (H (H Xd)) (G (F XK))) (I (b5 (F (E YY)) (Z (G (E YX)) nd)) a4) (O (E z0c))) (c7 cP (E (E YY)) (c0 (a9 (H (H Xd)) (G (F XK))) (I (b5 (G (G YZ)) (Z (H (E YX)) mD)) a4) (N (E z0c))) (c0 (a9 (H (H Xd)) (H (F XK))) (I (b8 (O (F Xl)) (H (G XK)) (I (b7 4087 f1) (I jA (I wH (b3 jv (Z (E (E YX)) fz) (Z (G (G YY)) fz) (b7 4087 p3) a4)))) (O (E z0b))) (I (b8 (G (E Xd)) (E (G XK)) (b3 jw (b7 4087 uI) (b7 4087 mx) ga (b3 wH jv (Z (H (G YY)) og) (b8 (N (F Xl)) (F (G XK)) (I wM a4) (N (E z0b))) a4)) (G z0c)) (b3 (Z (E (G YY)) fE) wQ (Z (H (H YY)) fL) (b8 (H (F Xb)) (H (H XK)) (I jA (I (Z (F (H YY)) wS) (I fB (b3 (Z (E (H YY)) eT) wM (b7 4087 (Z (G (F YY)) eV)) (b7 4087 jr) a4)))) (N (H z0c))) (b3 wX (Z (F (F YY)) (b8 (G (E Xg)) (F (H XK)) (I fz a4) (O (F z0c)))) jw (Z (G (E YY)) (b8 (E (E Xh)) (E (H XK)) (I (Z (E (F YY)) wS) a4) (N (F z0c)))) (b3 (b7 4087 nt) (b7 4087 uI) (b7 4087 f1) rb a4))))) (G (G z0d))))))) (I (i1 h9 i2 (N (O (E ZC))) qN) (I (i1 h9 i2 (N (E ZC)) eH) (I z88 (I z94 a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(2533013106:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c9 (Dg c9) (g5 y0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp cF i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 y0 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 y0 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (bG Fs (Nat.le_of_not_lt h))
 have hfin:g5 (I3 C.gates y0) C.output=g4:=by
  rw [← cE,g5,bM,List.map_map]
  congr 1;unfold y0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O9 (nu2:=1) (bN C.gates hF G7.1 G7.2.1 12 y0 (Dg c9) Fs cT hinv C.output hfin) hs (by rw [Yg];exact hN)
 rw [← G7.2.2] at hb
 exact bC hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (2533013106:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124705__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[8,11]⟩,⟨.or,[1,8]⟩,⟨.or,[10,13]⟩,⟨.or,[2,7]⟩,⟨.or,[0,1]⟩,⟨.and,[12,16]⟩,⟨.or,[15,17]⟩,⟨.or,[9,11]⟩,⟨.and,[3,19]⟩,⟨.or,[5,18]⟩,⟨.and,[14,21]⟩,⟨.or,[14,20]⟩,⟨.or,[18,23]⟩,⟨.not,[22]⟩,⟨.and,[24,25]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124705__k15_aux
open PEqualNP.Outside.V_meta_124705__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124705__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
