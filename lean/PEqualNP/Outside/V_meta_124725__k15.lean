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
namespace PEqualNP.Outside.V_meta_124725__k15_aux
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
def g4:ℕ:=3469223224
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
lemma cE:w8 (Fq.map (fun p=>(3469223224:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
abbrev b3:=63
abbrev b8:=4032
abbrev b9:=0x3f000
abbrev cP:=0xfc0000
abbrev cU:=0x3f000000
abbrev cV:=0xfc0000000
abbrev cW:=0x41041041
abbrev cX:=0x82082082
abbrev cY:=0x104104104
abbrev cZ:=0x208208208
abbrev dg:=0x410410410
abbrev dh:=0x820820820
abbrev di:List (ℕ×ℕ):=[]
abbrev s7:=0x596580
abbrev s8:=B 4093
abbrev s9:=0x482500
abbrev ta:=0x114080
abbrev tb:=0xfffff
abbrev tc:=B 3967
abbrev td:=0x5d75c0
abbrev te:=B 3965
abbrev tf:=0x1550c0
abbrev tg:=0x7ffffffff
abbrev th:=[(s7,7)]
abbrev ti:=0x8c08c08e3
abbrev tj:=B 2015
abbrev tk:=0x9c09c0027
abbrev tm:=58254
abbrev tn:=B 4094
abbrev tp:=0x3ffff
abbrev tq:=0x1e79e
abbrev tr:=B 3838
abbrev ts:=0x1c286
abbrev tu:=[(tm,6)]
abbrev tv:=0x9809809a6
abbrev tw:=0x9c09c09c0
abbrev tx:=0x2ebae
abbrev ty:=B 3966
abbrev tz:=0x2ca86
abbrev tA:=0xffffffff
abbrev tB:=0x940940965
abbrev tC:=0x9c09c09e7
abbrev tD:=0xc0880120
abbrev tE:=0x9001408c7
abbrev tF:=0xfffffffffffffff
abbrev tG:=[(ti,9),(tk,9),(tv,9),(tw,9),(tB,9)]
abbrev tH:=0x1084210
abbrev tI:=0x118c631
abbrev tJ:=0xb6db4002d
abbrev tK:=B 2031
abbrev tL:=91542
abbrev tM:=B 4091
abbrev tN:=0x1a69a
abbrev tO:=[(tL,7),(tN,7)]
abbrev tP:=0x5d7000017
abbrev tQ:=B 3071
abbrev tR:=0x8a089f89c7da79981889080f7ce78d70a6896486073443833c2401380
abbrev tS:=0x16016016
abbrev tT:=0x4c0013013
abbrev tU:=0x5d7017017
abbrev tV:=0xc6002010
abbrev tW:=0x511015007
abbrev tX:=[(tP,9),(tS,7),(tT,7)]
abbrev tY:=0x596596
abbrev tZ:=0x482510
abbrev t4:=0x114086
abbrev t6:=0xfffffffff
abbrev t7:=[(tL,7)]
abbrev uA:=0x69a69a
abbrev uB:=0x5543ce2482842030c21c1
abbrev uC:=0x79e79e
abbrev uD:=0x482518
abbrev uE:=0x31c286
abbrev uF:=0x7fffffffffffffff
abbrev uG:=[(tq,9),(tY,8),(uA,8)]
abbrev uH:=0x5d75c0017
abbrev uI:=0x5d75d7017
abbrev uJ:=0xc6482010
abbrev uK:=0x511155007
abbrev uL:=0xffffffffffffffffffffffff
abbrev uM:=[(tU,10),(uH,10)]
abbrev uN:=0x9e79e7027
abbrev uO:=B 2047
abbrev uQ:=62415
abbrev uR:=B 4092
abbrev uS:=0x7ffffff
abbrev uT:=B 4090
abbrev uU:=95703
abbrev uV:=B 3007
abbrev uW:=[(tL,6)]
abbrev uX:=0x1c00071c7
abbrev uY:=B 4062
abbrev uZ:=0x8107ca348784302181
abbrev vm:=0x34000d34d
abbrev vn:=B 4030
abbrev vo:=0x85e78f80e84d78c3898071c63431c2781040
abbrev vp:=0x2c000b00b
abbrev vq:=0x34000034d
abbrev vr:=0x38000038e
abbrev vs:=0x3c000f3cf
abbrev vt:=0xc0002108
abbrev vu:=0x30000d2c7
abbrev vv:=0x7fffffffffffff
abbrev vw:=[(uQ,9)]
abbrev vx:=[(uX,9)]
abbrev vy:=[(vm,9)]
abbrev vz:=[(vp,7),(uQ,7),(tm,6),(vq,6),(vr,6)]
abbrev vA:=0x139ce52
abbrev vB:=0x9c00279e7
abbrev vC:=0x8c08c0023
abbrev vD:=0x9a69a6
abbrev vE:=0x5d45135d050f3ce38b4ca4493483872052c4143382081
abbrev vF:=0x940965940
abbrev vG:=0x9c09e79e7
abbrev vH:=0xc0882120
abbrev vI:=0x9001658c7
abbrev vJ:=0x7ffffffffffffffffffffff
abbrev vK:=[(vB,10),(vC,7),(vD,7),(vF,7)]
abbrev vL:=0x84210
abbrev vM:=0x9ce70
abbrev vN:=0x16000596
abbrev vO:=B 4079
abbrev vQ:=0x71a71971669465340e38d4ca588507344402381
abbrev vR:=0x16580016
abbrev vS:=0x16580596
abbrev vT:=0x6480510
abbrev vU:=0x10100086
abbrev vV:=[(vN,7),(vR,7)]
abbrev vW:=0x1a69a01a
abbrev vX:=0x71b6da71971669555465365070f68d40a3c83476846430c2701
abbrev vY:=0x1e01e01e
abbrev vZ:=0x79e01e
abbrev v4:=0x5545523ce3cc1c62842031821c1
abbrev v5:=0x1e79e01e
abbrev v6:=0xe482018
abbrev v7:=0x1031c006
abbrev wc:=0xffffffffffffffff
abbrev wd:=[(vW,9),(vY,8),(vZ,8)]
abbrev we:=0x2ebae02e
abbrev wf:=0x75c5d66d345050f68d144583402701
abbrev wg:=0xb6db40b40
abbrev wh:=0x71970a688647344382401
abbrev wi:=0x1a01a01a
abbrev wj:=0x1c71c
abbrev wk:=0x1c204
abbrev wl:=0x1a00069a
abbrev wm:=0x16580580
abbrev wn:=0x6480500
abbrev wo:=0x10100080
abbrev wp:=0x1c00071c
abbrev wq:=0x1e01e79e
abbrev wr:=0xe002518
abbrev wt:=0x1001c286
abbrev wu:=[(tS,7),(wi,7),(tm,6),(wj,6),(vN,6),(wl,6),(wp,6)]
abbrev wv:=0x421084210
abbrev ww:=0x4e739ce52
abbrev wx:=[(tq,9)]
abbrev wy:=0x6da3ce2842032421c1
abbrev wz:=0x38038e
abbrev wA:=0x78079e
abbrev wB:=0x480518
abbrev wC:=0x300286
abbrev wD:=[(wz,6)]
abbrev wE:=0xe00e38e
abbrev wF:=B 3711
abbrev wG:=B 3583
abbrev wH:=B 3327
abbrev wI:=B 2815
abbrev wJ:=0x16016596
abbrev wK:=0x6002510
abbrev wL:=0x10014086
abbrev wM:=[(tS,7)]
abbrev wN:=0x16016580
abbrev wO:=0x71a71669465340e288
abbrev wP:=[(vN,6),(wN,6),(tL,6),(tS,6)]
abbrev wQ:=0x8c631
abbrev wR:=0x175c05c0
abbrev wS:=0x111400c0
abbrev wT:=[(wm,6)]
abbrev wU:=0x1c01c71c
abbrev wV:=B 3839
abbrev wW:=[(wE,9)]
abbrev wX:=[(wJ,9)]
abbrev wY:=[(wJ,8),(wU,7),(tm,6),(vN,6)]
abbrev wZ:=0x9ce51
abbrev xA:=0x3ce2482842030c21c1
abbrev xB:=0x580596
abbrev xC:=0x480510
abbrev xD:=0x100086
abbrev xE:=[(vN,7),(vR,7),(xB,6),(wm,6)]
abbrev xF:=0x94a31
abbrev xG:=0x1e00079e
abbrev xH:=0x6d668a5096444c31c2
abbrev xI:=[(xG,9)]
abbrev xJ:=0x1a01a69a
abbrev xK:=0x6da3ce2482842030c21c1
abbrev xL:=[(wJ,8),(xJ,8),(wU,7),(vN,6),(wN,6),(wl,6),(wp,6),(tN,6),(tS,6)]
abbrev xM:=0x108421084210
abbrev xN:=0x139ce739ca31
abbrev xO:=0xaebac002b
abbrev xP:=0x36d80d80
abbrev xQ:=B 4087
abbrev xR:=[(s7,6)]
abbrev xS:=0x3a000eba
abbrev xT:=0x32cb2
abbrev xU:=0x44e2c82052841421c1
abbrev xV:=0xcb2cb2
abbrev xW:=0xc82430
abbrev xX:=0x30882
abbrev xY:=[(xT,6)]
abbrev xZ:=0x32c80cb2
abbrev x3:=0x1a680680
abbrev yA:=0x1a68001a
abbrev yB:=0x3ae80eba
abbrev yC:=0xac80438
abbrev yD:=0x30200a82
abbrev yE:=[(xS,7),(xZ,7),(wl,6),(x3,6),(yA,6)]
abbrev yF:=0x1294a31
abbrev yG:=0xaaaaaa
abbrev yH:=0x5d655451251149048f48e48b4ca3093481c64c53431c1
abbrev yI:=0xbae02e
abbrev yJ:=0x9a6980
abbrev yK:=0xb00b2c
abbrev yL:=0x5d054e50d40b2ca3893482472851442031c20c1
abbrev yM:=0xbaebae
abbrev yN:=0x882128
abbrev yO:=0x32ca86
abbrev yP:=[(yG,7),(yI,7),(yJ,6),(yK,6)]
abbrev yQ:=B 3067
abbrev yR:=0x9a60009a6
abbrev yS:=0x2e000bae
abbrev yT:=0xbae00002e
abbrev yU:=0x70071c
abbrev yV:=0x55455358a5094c82472842031c20c1
abbrev yW:=0x71c71c
abbrev yX:=0x400518
abbrev yY:=0x31c204
abbrev yZ:=[(yU,6)]
abbrev y3:=0xbae000b80
abbrev y4:=0xbae000bae
abbrev y5:=0x8e000128
abbrev zA:=0xb20000a86
abbrev zB:=[(yR,9),(yS,9),(yT,9),(y3,8)]
abbrev zC:=0x94631
abbrev zD:=0x2e02ebae
abbrev zE:=0x965940940
abbrev zF:=0x9e79c0000
abbrev zG:=B 4029
abbrev zH:=0x9e70009c0
abbrev zI:=0x9e79c09c0
abbrev zJ:=0xc6880100
abbrev zK:=0x9211408c0
abbrev zL:=[(zE,9),(tw,9),(zF,9),(zH,8)]
abbrev zM:=B 3835
abbrev zN:=B 4089
abbrev zO:=B 3455
abbrev zP:=B 1919
abbrev zQ:=0x44f2c9143
abbrev zR:=B 4083
abbrev zS:=0x2a02aaaa
abbrev zT:=B 1535
abbrev zU:=0x75b7566d465349151050f48e4cd48c30b34a4894c81c63454c31c1
abbrev zV:=0x260269a6
abbrev zW:=B 2043
abbrev zX:=B 3581
abbrev zY:=0x26026026
abbrev zZ:=B 2027
abbrev Ai:=B 1787
abbrev Aj:=B 2042
abbrev Ak:=0xe002128
abbrev Al:=0x2002ca86
abbrev Am:=[(tx,9)]
abbrev An:=B 2041
abbrev Ao:=B 1915
abbrev Ap:=B 1531
abbrev Aq:=[(zS,9)]
abbrev Ar:=[(zV,9),(tx,8),(zY,7)]
abbrev As:=0x2aa80aaa
abbrev At:=B 2045
abbrev Au:=0x9809a6
abbrev Av:=0x260009a6
abbrev Aw:=0x2cb00b00
abbrev Ax:=0x2eb80bae
abbrev Ay:=0xe880128
abbrev Az:=0x20300a86
abbrev AA:=[(As,9),(Au,7),(yK,7),(Av,7),(Aw,7)]
abbrev AB:=0x139ce71
abbrev AC:=0x3aeba
abbrev AD:=0x38a82
abbrev AE:=[(tN,7)]
abbrev AF:=0x3a03a03a
abbrev AG:=0xa002038
abbrev AH:=0x30038002
abbrev AI:=[(wi,7)]
abbrev AJ:=0x32032cb2
abbrev AK:=0x2002430
abbrev AL:=0x30030882
abbrev AM:=[(xT,7)]
abbrev AN:=0x3a03aeba
abbrev AO:=0xa002438
abbrev AP:=0x30038a82
abbrev AQ:=[(AC,8),(AF,8),(zS,8),(AJ,8),(xJ,8)]
abbrev AR:=0x5c05d75c0
abbrev AS:=0x8a089d81c7db7996d659359175050f44e38d4cc4cb64a4893481c6385304203181
abbrev AT:=0x5d70175c0
abbrev AU:=0x8a081f89e89d79c81b6da7d145078f74e38d68c68b34a6096481c6385304203181
abbrev AV:=0x5d75c05c0
abbrev AW:=0x16596580
abbrev AX:=0x596596580
abbrev AY:=0x86482500
abbrev AZ:=0x510114080
abbrev A6:=0xffffffffffffff
abbrev A7:=[(AW,9)]
abbrev Ba:=0x1c70071c0
abbrev Bb:=0x81f7de79a8197d88167d479369060d64a348407386604302181
abbrev Bc:=0x596580580
abbrev Bd:=0x4c04d34c0
abbrev Be:=0x580596580
abbrev Bf:=0x596016580
abbrev Bg:=0x5d75d75c0
abbrev Bh:=0xc6482500
abbrev Bi:=0x5111550c0
abbrev Bj:=0x7ffffffffffffffffffffffff
abbrev Bk:=[(AR,10)]
abbrev Bl:=B 4085
abbrev Bm:=B 4077
abbrev Bn:=[(AT,10)]
abbrev Bo:=B 4061
abbrev Bp:=[(AR,10),(AT,10),(wR,9)]
abbrev Bq:=[(AV,10),(AX,10),(td,9),(Ba,9)]
abbrev Br:=[(AR,10),(AT,10),(AW,9),(Bc,9),(Ba,8),(Bd,8),(Be,8),(Bf,8)]
abbrev Bs:=0x8421084210
abbrev Bt:=0x9ce7394a31
abbrev Bu:=0xaebaeb02b
abbrev Bv:=0xaebaebaeb
abbrev Bw:=0xca882028
abbrev Bx:=0xa21269ac3
abbrev By:=0x7fffffffffffffffffffffffffffffffff
abbrev Bz:=[(Bu,12)]
abbrev BA:=0xd80db6
abbrev BB:=0x51145044d4ca3485c44422c1
abbrev BC:=0x36000db6
abbrev BD:=0x75038b68a3456441c2
abbrev BE:=0x36d80db6
abbrev BF:=0x6c80530
abbrev BG:=0x30100886
abbrev BH:=[(BA,8),(BC,8),(Au,7),(xZ,7),(xB,6),(wm,6)]
abbrev BJ:=0x21084210
abbrev BK:=0x27394a31
abbrev BL:=[(xP,9)]
abbrev BM:=0x170005d7
abbrev BN:=0x71a71971669465361240e38d4ca588507486344402381300
abbrev BO:=0x175c05d7
abbrev BP:=0x111400c7
abbrev BQ:=[(vS,9),(BM,8)]
abbrev BR:=0xcb2c80
abbrev BS:=B 1023
abbrev BT:=[(BR,6)]
abbrev BU:=B 4086
abbrev BV:=B 4078
abbrev BW:=[(vN,7)]
abbrev BX:=0x269809a6
abbrev BY:=0x75c6995d050e4cd40b2ca348387144081
abbrev BZ:=[(vN,6)]
abbrev B6:=0x75068e64d38b2ca348407345144402381
abbrev B7:=0x34000d34
abbrev B8:=[(BA,9)]
abbrev B9:=[(BX,9)]
abbrev Ca:=[(vS,8),(Av,7),(B7,7),(xZ,7)]
abbrev Cb:=0x94a51
abbrev Cc:=[(vS,9)]
abbrev Cd:=0x35000d75
abbrev Ce:=0x175c0017
abbrev Cf:=0x279c0027
abbrev Cg:=0x37dc0df7
abbrev Ch:=0x311408c7
abbrev Ci:=[(BE,10)]
abbrev Cj:=[(BO,10)]
abbrev Ck:=B 3070
abbrev Cl:=[(BE,10),(Cd,8),(Av,7),(Ce,7),(Cf,7)]
abbrev Cm:=0x139ce50
abbrev Cn:=0x3cf3cf3c
abbrev Co:=0x75c5d6450144
abbrev Cp:=0x2ebaebae
abbrev Cq:=0xe882128
abbrev Cr:=0x2032ca86
abbrev Cs:=[(we,10)]
abbrev Ct:=0xb80bae
abbrev Cu:=[(Ct,9)]
abbrev Cv:=[(yM,10)]
abbrev Cw:=[(Ax,10)]
abbrev Cx:=0x1e78001e
abbrev Cy:=[(Cx,9)]
abbrev Cz:=0x38e38e
abbrev CA:=0x69a01a
abbrev CB:=0x68069a
abbrev CC:=[(Cz,9)]
abbrev CD:=[(vZ,9)]
abbrev CE:=[(vZ,8),(CA,7),(tm,6),(wz,6),(CB,6),(yU,6),(wj,6)]
abbrev CF:=0x4e739ce51
abbrev CG:=0x75b7566d569465355145054f50e4cd38b2ca5093451444c31c2
abbrev CH:=[(we,10),(zD,10)]
abbrev CI:=[(yM,10),(zD,10)]
abbrev CJ:=[(tq,7),(tY,7)]
abbrev CK:=0x2cb00b2c
abbrev CL:=0x2cb2cb2c
abbrev CM:=0xc800128
abbrev CN:=0x2032ca04
abbrev CO:=0x3fffffffffffff
abbrev CP:=[(CK,8)]
abbrev CQ:=0xe00e00e
abbrev CR:=[(Ax,10),(yM,9),(zD,9),(CL,9),(yI,7),(zS,7),(tm,6),(CQ,6)]
abbrev CS:=0xa52738c630
abbrev CT:=[(zD,10),(we,10)]
abbrev CU:=0x69969175068f44e38b64a4493452c41431c2
abbrev CV:=0x269a6026
abbrev CW:=[(Ax,10),(yM,9),(zD,9),(zV,7),(CV,7)]
abbrev CX:=0x139c630
abbrev CY:=0xdf7dc0dc0
abbrev CZ:=0x9e79e7
abbrev C0:=0x882120
abbrev C1:=0x1658c7
abbrev C2:=[(vD,9)]
abbrev C3:=0x270279e7
abbrev C4:=0x37037df7
abbrev C5:=0x6002530
abbrev C6:=0x310358c7
abbrev C7:=[(C3,10)]
abbrev C8:=0x3cf00f3cf
abbrev Da:=0xce002108
abbrev Db:=0x30100d2c7
abbrev Dc:=[(vs,10)]
abbrev Dd:=0xbefbc0bc0
abbrev De:=0xf00f3cf
abbrev Df:=0xe002108
abbrev Dh:=0x100d2c7
abbrev Di:=[(uQ,7)]
abbrev Dj:=0xdb6d80
abbrev Dk:=0xdf7dc0
abbrev Dl:=0xc82500
abbrev Dm:=0x1758c0
abbrev Dn:=[(Dj,8),(td,8)]
abbrev Do:=0x1f01f01f
abbrev Dp:=0x1f01f7df
abbrev Dq:=0x1101d2c7
abbrev Dr:=[(wq,10),(De,9),(Do,9)]
abbrev Ds:=0xaebac0aeb
abbrev Dt:=0x555000555
abbrev Du:=B 3039
abbrev DA:=0x8a089e89c89a79889080f78e70d40a6892886074061841832423c13c0
abbrev DB:=0x4d30004c0
abbrev DC:=0x580000596
abbrev DD:=B 4063
abbrev DE:=0x89080e7cd
abbrev DF:=0x5d70005d7
abbrev DG:=0xc6000510
abbrev DH:=0x5110000c7
abbrev DI:=[(Dt,9),(tP,9),(DB,7),(DC,7)]
abbrev DJ:=0x9ce31
abbrev DK:=0x6db0006db
abbrev DL:=0x75d74001d
abbrev DM:=B 3055
abbrev DN:=B 3951
abbrev DO:=B 3063
abbrev DP:=B 3069
abbrev DQ:=[(CB,6)]
abbrev DR:=0x1e780780
abbrev DS:=0x69664a4c86c4542241
abbrev DT:=0x1e78079e
abbrev DU:=0xe480518
abbrev DV:=0x10300286
abbrev DW:=[(Cx,9),(vS,9),(wA,9),(DR,9)]
abbrev DX:=0x75c6995d054f50e4cd5cb5ca5494c8507144081
abbrev DY:=B 2943
abbrev DZ:=B 2559
abbrev EA:=[(tN,6)]
abbrev EB:=[(vN,7),(tS,7)]
abbrev EC:=0x1a01a680
abbrev ED:=[(AC,9)]
abbrev EE:=[(xJ,9)]
abbrev EF:=[(wl,7),(EC,7),(AJ,7),(tN,6),(xT,6)]
abbrev EG:=0x139ca52
abbrev EH:=0x69a680
abbrev EI:=[(tY,9)]
abbrev EJ:=[(wA,9)]
abbrev EK:=[(tq,8),(EH,6),(xB,6),(yU,6),(s7,6)]
abbrev EL:=0x78078079e
abbrev EM:=0x89084f80e7cd
abbrev EN:=0x6db6c001b
abbrev EO:=0x1d00075d
abbrev EP:=0x8a089e89c89a81889080f78e70d689607406204183381380
abbrev EQ:=0x34d00034d
abbrev ER:=0x659000659
abbrev ES:=0x75d00075d
abbrev ET:=0x4c000518
abbrev EU:=0x711000245
abbrev EV:=[(EO,9)]
abbrev EW:=[(Dt,9)]
abbrev EX:=[(EQ,9)]
abbrev EY:=[(ER,8),(Dt,7),(vq,6),(wp,6)]
abbrev EZ:=[(tL,7),(wN,7)]
abbrev E7:=0x596000596
abbrev E8:=0x5d70005c0
abbrev E9:=[(BM,9),(E7,9),(E8,9),(Dt,9),(tP,9)]
abbrev Fw:=B 3551
abbrev Fx:=0x1c70071c
abbrev Fy:=B 3567
abbrev Fz:=B 3963
abbrev FA:=0x38e00e38
abbrev FB:=0x3cf00f00
abbrev FC:=0x75b7596576565d55546d05ce58d38b68a2c95475042c2241
abbrev FD:=B 3837
abbrev FE:=[(wN,7)]
abbrev FG:=[(xB,6)]
abbrev FH:=0x3c000f3c
abbrev FI:=0x3cf00f3c
abbrev FJ:=0xcc00538
abbrev FK:=0x30300a04
abbrev FL:=[(Fx,9),(FA,9),(FB,9),(CK,9),(FH,9)]
abbrev FM:=0x2eb80b80
abbrev FN:=0xaebac0000
abbrev FO:=0xce880100
abbrev FP:=0xb21340ac0
abbrev FQ:=[(wg,10),(FM,9),(zF,9),(FN,9)]
abbrev FR:=0xefbec0ec0
abbrev FT:=B 3575
abbrev FU:=0x69a00069a
abbrev FV:=0x38e00038e
abbrev FW:=0x71c00071c
abbrev FX:=0x78000079e
abbrev FY:=0x79e00079e
abbrev FZ:=0x8e000518
abbrev F0:=0x710000286
abbrev F1:=[(FU,9),(FV,9),(FW,9),(FX,9)]
abbrev F2:=B 3579
abbrev F3:=0x6da6d955455358a5094c82472842031c20c1
abbrev F4:=[(FB,9),(FH,9),(Fx,9)]
abbrev F5:=B 3582
abbrev F6:=0xe38038e
abbrev F7:=0x1c70001c
abbrev Ga:=[(F6,9)]
abbrev Gb:=[(vS,8),(wz,6),(CB,6),(yU,6),(vN,6),(wl,6),(F7,6),(yA,6),(wp,6)]
abbrev Gc:=0x139ce739ce71
abbrev Gd:=0x1a68069a
abbrev Gf:=[(vS,9),(Gd,9)]
abbrev Gg:=[(vN,6),(wl,6),(x3,6),(F7,6),(wm,6),(yA,6),(wp,6)]
abbrev Gh:=0x4e739ce73
abbrev Gi:=0x1f7c07df
abbrev Gj:=0x113402c7
abbrev Gk:=[(DT,10)]
abbrev Gl:=B 4075
abbrev Gm:=0x32000cb2
abbrev Gn:=0x36036db6
abbrev Go:=0x30034886
abbrev Gp:=[(BC,9)]
abbrev Gq:=[(zV,8),(vN,7),(Gm,7)]
abbrev Gr:=0x89f81e89d7588117d078e60d74b64a688707746445344382401440
abbrev Gs:=0x3c03c03cf
abbrev Gu:=0x36db6
abbrev Gv:=[(Gu,9)]
abbrev Gw:=0x269a6
abbrev Gx:=0x34d34
abbrev Gy:=[(BC,8),(wN,7),(Gw,6),(Gx,6),(vN,6),(tL,6),(xT,6)]
abbrev Gz:=0x36036036
abbrev GA:=[(zV,9),(Gz,8),(wJ,8),(BC,8)]
abbrev GB:=0x8c630
abbrev GE:=0x3cf0003cf
abbrev GF:=B 4031
abbrev GG:=0x86085f85e85b85a8596d88568157d47936d068f64e60d38a5073863c42425413c0
abbrev GH:=0x81f89d7dc81a6997988117d078e60d40b44a2887074064451442c2741440
abbrev GI:=0x269a69a6
abbrev GJ:=0x6882120
abbrev GK:=0x20124886
abbrev GM:=[(zV,9)]
abbrev GN:=0x7df00001f
abbrev GO:=0x8a186085f7de89d7dc7db6da7d98188578147d379170e6cd60b687385204683382501080
abbrev GP:=0x7df0007c0
abbrev GQ:=0x8a085f7de89d81c7da7d97188578147d379170e6cd60b68a389688507246285242181
abbrev GR:=0x86085f85e85b85a8596d88568157d47936d068f64e60d3ca5473c6384203501380
abbrev GS:=0x26980980
abbrev GT:=[(vD,8),(GS,7),(CV,7)]
abbrev GU:=0x1c71c71c
abbrev GV:=0xc400518
abbrev GW:=0x1031c204
abbrev GX:=[(Fx,9)]
abbrev GY:=0x1f0007df
abbrev GZ:=0x8a186068a7096c8606204283242180
abbrev G0:=0x6db00001b
abbrev G1:=0x7df0007df
abbrev G2:=0xce000518
abbrev Ha:=0x7110002c7
abbrev Hb:=[(DF,10)]
abbrev Hc:=[(DK,10)]
abbrev Hd:=B 4047
abbrev He:=B 4015
abbrev Hf:=[(GE,10),(DF,10),(DK,10),(GN,10),(GP,10)]
abbrev Hg:=[(DF,10),(DK,10),(GE,10),(FY,10),(GN,10),(GP,10)]
abbrev Hh:=0x2318c631
abbrev Hi:=[(DF,10),(DK,10),(ES,10),(FY,10),(GY,10),(GP,10)]
abbrev Hj:=[(DF,10),(DK,10),(GE,10),(ES,10),(xG,9),(E8,8),(G0,8)]
abbrev Hk:=0x4e728c631
abbrev Hl:=0x7df7c001f
abbrev Hm:=0x75d740740
abbrev Hn:=0x34034034d
abbrev Ho:=0x75d74075d
abbrev Hp:=0x4c400518
abbrev Hq:=0x711340245
abbrev Hr:=[(ES,10),(DL,9),(Hm,9),(Fx,7),(Dt,7),(Hn,7)]
abbrev Hs:=0x2739c630
abbrev Ht:=0x7df7c07df
abbrev Hu:=B 3775
abbrev Hv:=0xce480518
abbrev Hw:=0x7113402c7
abbrev Hx:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev Hy:=[(Gi,11)]
abbrev Hz:=[(DF,10),(Gs,10),(ES,10),(FY,10),(vS,9)]
abbrev HA:=0x1394a52
abbrev HB:=B 3823
abbrev HC:=[(G1,12)]
abbrev HD:=[(Hl,11),(Ho,11),(DF,10),(Gs,10),(DT,10),(AV,10),(FY,10)]
abbrev HE:=0x4a5294a31
abbrev HF:=0x9e70009e7
abbrev HG:=B 3807
abbrev HH:=0x2eb8002e
abbrev HI:=0x2c000b2c
abbrev HJ:=[(HH,9),(F6,9),(GS,7),(HI,7)]
abbrev HK:=0xd75d40d40
abbrev HL:=B 3831
abbrev HM:=0x79e78079e
abbrev HN:=0x8e480518
abbrev HO:=0x710300286
abbrev HP:=0xfffffffffffffffffffffffff
abbrev HQ:=[(FY,11)]
abbrev HR:=0x1e79e79e
abbrev HS:=0x3ef80fbe
abbrev HT:=0xec80538
abbrev HU:=0x30300a86
abbrev HV:=[(BE,11)]
abbrev HW:=0xb6d000b6d
abbrev HX:=0x5d70175d7
abbrev HY:=0xc6002510
abbrev HZ:=0x5110150c7
abbrev Ia:=0x33cf3
abbrev Ib:=[(Gn,10),(zV,9),(Cd,8),(tS,7),(Ia,7)]
abbrev Ic:=0x139ca30
abbrev Id:=[(tP,9)]
abbrev Ie:=0x9e7027027
abbrev If:=0x8e275c450144
abbrev Ig:=0x1c00071c0
abbrev Ih:=0x81078d7ca348407386784302181
abbrev Ii:=0x4c00134c0
abbrev Ij:=0x540000555
abbrev Ik:=0x5c00175c0
abbrev Il:=0x5c00175d7
abbrev Im:=0xc0002510
abbrev In:=0x5000150c7
abbrev Io:=[(uU,9)]
abbrev Ip:=[(Ig,7),(Ii,7),(Ij,7)]
abbrev Iq:=[(Ik,8),(Ig,7),(Ii,7),(uU,7),(tL,6),(Ij,6),(DC,6)]
abbrev Ir:=0x4e7394a51
abbrev Is:=0xcc0033cf3
abbrev It:=0xcf3000cf3
abbrev Iu:=[(tC,10)]
abbrev Iv:=0x9e70279e7
abbrev Iw:=0x8e075a75769465361244e2052c21c1180
abbrev Ix:=0xcf3033cf3
abbrev Iy:=0xc2002430
abbrev Iz:=0xc310318c3
abbrev IA:=[(Is,10)]
abbrev IB:=0xdb6036db6
abbrev IC:=0x86002530
abbrev ID:=0xd30034886
abbrev IE:=[(Gn,10)]
abbrev IF:=0x6c001b6db
abbrev IG:=0x7c001f7df
abbrev IH:=0xc0002518
abbrev II:=0x70001d2c7
abbrev IJ:=[(IF,10),(vs,10)]
abbrev IK:=0xdc0037df7
abbrev IL:=0x8e144f2c9143
abbrev IM:=0xdb6000db6
abbrev IN:=0x8d189080e7cd
abbrev IP:=0x9e7000027
abbrev IQ:=0xaebaeb
abbrev IS:=0x882028
abbrev IT:=0x269ac3
abbrev IU:=[(yG,8)]
abbrev IV:=0x35035d75
abbrev IW:=0xcc0033033
abbrev IX:=0xcf3033033
abbrev IY:=0xc2002030
abbrev IZ:=0xc31031003
abbrev I9:=[(IW,8)]
abbrev Ja:=0xdb6036036
abbrev Jb:=0xdf7037df7
abbrev Jc:=0xc6002530
abbrev Jd:=0xd310358c7
abbrev Je:=0xffffffffffffffffffffffffffffffffffff
abbrev Jf:=[(HX,11)]
abbrev Jg:=[(C4,11),(tU,10),(Ie,10),(Is,10),(It,10)]
abbrev Jh:=0x1294a51
abbrev Ji:=[(Iv,11),(Ix,11),(IB,11),(IK,11),(C4,11),(DF,10),(tU,10)]
abbrev Jj:=0x4a518c631
abbrev Jk:=[(Gn,10),(IM,10),(Is,10),(It,10),(vB,10),(tP,9),(IP,9),(IV,9),(Ja,9)]
abbrev Jl:=0x139ce7294a52
abbrev Jm:=[(vB,10)]
abbrev Jn:=[(HX,11),(Iv,11)]
abbrev Jo:=[(HX,11),(IB,11)]
abbrev Jp:=[(HX,11),(Ix,11)]
abbrev Jq:=[(xJ,8),(xS,7),(AJ,7),(zS,7)]
abbrev Jr:=0x88e38c7ca788307344382401380
abbrev Js:=[(Dt,9),(AT,9),(Ig,6),(tT,6)]
abbrev Jt:=0xa5231
abbrev Ju:=[(DF,10),(Il,10)]
abbrev Jv:=[(C4,11),(IK,11)]
abbrev Jw:=[(DF,10),(tU,10)]
abbrev Jx:=[(CZ,10),(tC,10)]
abbrev Jy:=[(Iv,11)]
abbrev Jz:=0xdf7000df7
abbrev JA:=0xc6000530
abbrev JB:=0xd310008c7
abbrev JC:=0x8e081f7dd79a8d98188d78157d479375168f64e60d38b3c93484473c62052431c22c1240
abbrev JD:=[(DF,10),(HF,10)]
abbrev JE:=[(IM,10)]
abbrev JF:=[(IM,10),(DF,10)]
abbrev JG:=0x60b64a6887077467857c48028818c0
abbrev JH:=0xd75000d75
abbrev JI:=0x4d3000013
abbrev JJ:=[(HF,9),(JH,9),(BC,8),(E8,8),(vN,6),(Av,6),(JI,6),(Ij,6)]
abbrev JK:=0xa529494a31
abbrev JL:=0x4c00134d3
abbrev JM:=[(JL,7)]
abbrev JN:=[(tP,7)]
abbrev JO:=[(Jz,11),(AT,9),(wJ,8),(Il,8),(tU,8)]
abbrev JP:=0x2b02baeb
abbrev JQ:=0x2d02db6d
abbrev JR:=0x2f000bef
abbrev JS:=0x2f02fbef
abbrev JT:=0x2102dac7
abbrev JU:=[(zD,10),(zV,9),(JP,9),(JQ,9),(De,9),(JR,9)]
abbrev JV:=0x2318c630
abbrev JW:=0xaeb02b02b
abbrev JX:=0x8e18dc85074f7cc7cb78a6093073451c46431c0
abbrev JY:=0xb6d00002d
abbrev JZ:=0x8e175b8d084f80e78d74a6c9688607144103040
abbrev J0:=[(tL,7),(s7,7)]
abbrev J1:=0x2e02e02e
abbrev J2:=0x75b6d97566d469351165050f3ce3cd44a3c83473454c44c31c21c1
abbrev J3:=0x170175d7
abbrev J4:=0x110150c7
abbrev J5:=[(uU,8)]
abbrev J6:=0xaeb000aeb
abbrev J7:=0x79e01e01e
abbrev J8:=0x8e002018
abbrev J9:=0x71001c006
abbrev Ka:=[(vY,8)]
abbrev Kb:=0xbae02e02e
abbrev Kc:=0xbef02fbef
abbrev Kd:=0xce002128
abbrev Ke:=0xb2102dac7
abbrev Kf:=[(C8,11)]
abbrev Kg:=[(JS,11),(JW,10),(vB,10),(EQ,9),(JY,9)]
abbrev Kh:=0x139ca51
abbrev Ki:=[(HF,10),(vs,10),(vB,10),(zS,9),(J1,9)]
abbrev Kj:=[(JW,10),(zD,10),(y4,10),(vs,10),(vB,10),(IP,9),(JP,9),(JQ,9),(J6,9),(Kb,9)]
abbrev Kk:=0x2108421084210
abbrev Kl:=0x2739ce7294a52
abbrev Km:=0x9e79c09e7
abbrev Kn:=0xc6880120
abbrev Ko:=0x9211408c7
abbrev Kp:=[(HF,10)]
abbrev Kq:=0xbef000bef
abbrev Kr:=0x8e085f7dd7da6d96d88576d461369280b609788487806205683802501080
abbrev Ks:=0x75d00001d
abbrev Kt:=0x269a6980
abbrev Ku:=0x2ebaeb80
abbrev Kv:=0xe882100
abbrev Kw:=0x2032ca80
abbrev Kx:=[(Kt,8)]
abbrev Ky:=0x3cf00f00f
abbrev Kz:=0x6db01b01b
abbrev KA:=0x5c0017017
abbrev KB:=0x7df01f01f
abbrev KC:=0xce002018
abbrev KD:=0x71101d007
abbrev KE:=[(Ks,9),(Ky,9),(Kz,9),(KA,7)]
abbrev KF:=0x9c631
abbrev KG:=0xbef02f02f
abbrev KH:=[(Kq,11),(KG,11)]
abbrev KI:=0x8606da3ce2032421c1180
abbrev KJ:=[(C8,11),(Iv,11)]
abbrev KK:=[(zD,10)]
abbrev KL:=[(zI,10)]
abbrev KM:=[(JS,11),(Kq,11)]
abbrev KN:=[(GE,10)]
abbrev KO:=0xbae02ebae
abbrev KP:=0x8e002128
abbrev KQ:=0xb2002ca86
abbrev KR:=[(C8,11),(KO,11)]
abbrev KS:=[(GE,10),(vs,10)]
abbrev KT:=0x3b03befb
abbrev KU:=0x31039ac3
abbrev KV:=[(AN,10)]
abbrev KW:=0xaeb02baeb
abbrev KX:=[(C8,11),(KW,11)]
abbrev KY:=[(Ig,6)]
abbrev KZ:=[(JW,9),(HF,9),(HW,9),(zD,9),(GE,9),(vs,8),(vB,8),(zV,7),(J1,7),(Ba,7)]
abbrev K0:=0x294a4e7294a52
abbrev K1:=B 3935
abbrev K2:=0x71c01c0
abbrev K3:=[(K2,6)]
abbrev K4:=[(HH,9),(CK,9),(F6,9),(As,9)]
abbrev K5:=B 3959
abbrev K6:=0xc80c80cb2
abbrev K7:=0x68068069a
abbrev K8:=[(tN,7),(xT,7)]
abbrev K9:=0xe80000eba
abbrev La:=0x8d189084f7cd
abbrev Lb:=0xa80a80aaa
abbrev Lc:=0xe80e80eba
abbrev Ld:=0x80c80438
abbrev Lf:=0xe00200a82
abbrev Lg:=[(K6,9),(K7,9),(K9,9),(Lb,8)]
abbrev Lh:=0xebaeba
abbrev Li:=0xefbefb
abbrev Lj:=0xc82438
abbrev Lk:=0x279ac3
abbrev Ll:=[(Lh,11)]
abbrev Lm:=0x5c05c0017
abbrev Ln:=0x5c05c05c0
abbrev Lo:=0x4c04c04d3
abbrev Lp:=0x580580596
abbrev Lq:=0x5c05c05d7
abbrev Lr:=0xc0480510
abbrev Ls:=0x5001400c7
abbrev Lu:=[(Lm,9),(Ln,9),(Lo,9),(Lp,9)]
abbrev Lv:=[(Il,10)]
abbrev Lw:=0x5d75d7
abbrev Lx:=0x1550c7
abbrev Ly:=[(tY,8)]
abbrev Lz:=0x7de89d81c7db7996d34d25915104cf48d2ca4092887074062c51444432c2741440
abbrev LA:=0x5c05d75d7
abbrev LB:=0xc0482510
abbrev LC:=0x5001550c7
abbrev LD:=[(Il,10),(Lw,9),(Lq,9),(AR,9)]
abbrev LE:=0x6c06db6db
abbrev LF:=0xc40c40c40
abbrev LG:=0xc40c40c71
abbrev LH:=B 3999
abbrev LI:=0x40c00430
abbrev LJ:=0xc00040841
abbrev LK:=[(LF,7)]
abbrev LL:=0x640640659
abbrev LM:=0x8a179689289185078f58d54b4873c6185283401400
abbrev LN:=0xe40000e79
abbrev LO:=0xa40a40a69
abbrev LP:=0x8e18578528d084e78d5cc30b54a4094882c73062852441031420c1400
abbrev LQ:=0xe40e40e40
abbrev LR:=0xe40e40e79
abbrev LS:=0x40c00438
abbrev LT:=0xe00240a41
abbrev LU:=[(LG,9),(LL,9),(LN,9),(LO,9),(LQ,9)]
abbrev LV:=0x74000075d
abbrev LW:=0x89084f80e78d1c6040
abbrev LX:=[(Dt,9),(ER,9),(FW,9),(LV,9)]
abbrev LY:=[(ES,11)]
abbrev LZ:=0xf7d000f7d
abbrev L0:=0xb6db40000
abbrev L1:=0x965940025
abbrev L2:=0xa69a40029
abbrev L3:=0x4c800028
abbrev L4:=0xb21340005
abbrev L5:=[(L0,9),(L1,9),(L2,9),(JY,9)]
abbrev L6:=B 4023
abbrev L9:=0x555540540
abbrev Ma:=[(L9,9),(AR,9),(AT,9),(Ba,7)]
abbrev Mb:=0x6db6db01b
abbrev Mc:=0x7df7df01f
abbrev Md:=0xce482018
abbrev Me:=0x71135d007
abbrev Mf:=0x3fffffffffffffffffffffffffffffffffffff
abbrev Mg:=[(Mb,11)]
abbrev Mh:=0xc40000c71
abbrev Mi:=[(Mh,7)]
abbrev Mj:=0x640000659
abbrev Mk:=0x89084e78d2481c62842030c21c11c0
abbrev Ml:=0xa40a40029
abbrev Mm:=[(LG,8),(Mj,7),(Ml,7)]
abbrev Mn:=0xec0ec0efb
abbrev Mo:=0xc0c80438
abbrev Mp:=0xe00240ac3
abbrev Mq:=[(LR,10)]
abbrev Mr:=0xec0efbefb
abbrev Ms:=0xc0c82438
abbrev Mt:=0xe00279ac3
abbrev Mu:=[(Mn,11)]
abbrev Mv:=0x3c03cf3cf
abbrev Mw:=0xc0082108
abbrev Mx:=0x30034d2c7
abbrev My:=0xfffffffffffffffffffff
abbrev Mz:=0x78079e79e
abbrev MA:=0x80482518
abbrev MB:=0x70031c286
abbrev MC:=[(uC,10)]
abbrev MD:=0x6c06db01b
abbrev ME:=0x8a17de89d85c7db7996d659555359175044f54d54c54b4ca4893071c56443431c0
abbrev MF:=0x78078001e
abbrev MG:=0x7c07df01f
abbrev MH:=0xc0482018
abbrev MI:=0x70035d007
abbrev MJ:=[(MD,10),(vZ,8),(MF,8),(vp,7),(tT,7)]
abbrev MK:=0x139ca50
abbrev ML:=0x6db01b
abbrev MM:=0x5543ce2842031c1180
abbrev MN:=0x3c03cf
abbrev MO:=0x1d75d
abbrev MP:=0x1d245
abbrev MQ:=[(wj,6)]
abbrev MR:=0x7df7df
abbrev MS:=0x35d2c7
abbrev MT:=[(uC,10),(ML,8),(uQ,7),(MN,7),(MO,7)]
abbrev MU:=0x74074075d
abbrev MV:=0x8a085f89e79c81a8997d87968158947d27d080e78d88c7ca8097888866446836020c1700
abbrev MW:=0x7c07c07df
abbrev MX:=0xc0480518
abbrev MY:=0x7003402c7
abbrev MZ:=[(MU,10)]
abbrev M0:=0x6c06c06db
abbrev M1:=0x8a17de89d85c7db7995956d34d25915504cf48d44b40a2c9747446405283701400
abbrev M2:=[(M0,10),(EL,10)]
abbrev M3:=[(EL,10)]
abbrev M4:=0x8605542842032421c1180
abbrev M5:=[(Gs,10)]
abbrev M6:=0x7c07c07c0
abbrev Na:=0x6c06c001b
abbrev Nb:=[(M0,10)]
abbrev Nc:=[(Lq,10)]
abbrev Nd:=B 4055
abbrev Nf:=[(EL,9),(M6,9),(Ln,8),(Na,8)]
abbrev Ng:=[(MU,10),(EL,10)]
abbrev Nh:=0x580580580
abbrev Ni:=0x68068001a
abbrev Nj:=0x2c02c000b
abbrev Nk:=[(Lq,9),(M0,9),(EL,9),(Ln,8),(Na,8),(Nh,6),(Ni,6),(Nj,6),(Ij,6),(DC,6),(Mj,6)]
abbrev Nl:=0x42108421084210
abbrev Nm:=0x5294a529294631
abbrev Nn:=[(Lq,9),(AR,9)]
abbrev No:=0x78079e01e
abbrev Np:=0x80482018
abbrev Nq:=0x70031c006
abbrev Nr:=[(vZ,8)]
abbrev Ns:=0x1c7007007
abbrev Nt:=[(Ns,7)]
abbrev Nu:=0x2c02cb00b
abbrev Nv:=0x7c07df7df
abbrev Nw:=0xc0482518
abbrev Nx:=0x70035d2c7
abbrev Ny:=[(Mv,11)]
abbrev Nz:=[(Mv,11),(Mz,11),(IG,11),(MG,11),(LA,11),(LE,11),(MR,11),(MW,11)]
abbrev NA:=0x8c6318c631
abbrev NB:=[(MR,11),(MD,10),(M0,10),(IF,10),(Hn,9),(LA,10)]
abbrev NC:=0x25394a51
abbrev ND:=[(MG,11),(M0,10),(uC,10),(EL,10),(IF,10),(vs,10),(No,9),(MU,9),(Lq,9),(uA,8),(Nu,8)]
abbrev NE:=0x52939ce5294a51
abbrev NF:=0x8605543ce2842032421c1180
abbrev NH:=[(MW,11)]
abbrev NI:=[(LA,11),(LE,11)]
abbrev NJ:=0x74001d75d
abbrev NK:=0x540540540
abbrev NL:=0x640640019
abbrev NM:=0x74075d75d
abbrev NN:=0x40400518
abbrev NO:=0x70035d245
abbrev NP:=[(NJ,10)]
abbrev NQ:=B 3519
abbrev NR:=[(LV,9),(Ij,7),(NK,7),(NL,7),(vm,7)]
abbrev NS:=[(NM,11)]
abbrev NT:=[(MR,11),(IG,11)]
abbrev NU:=[(IG,11),(MW,11)]
abbrev NV:=0x78001e79e
abbrev NW:=0x80002518
abbrev NX:=0x70001c286
abbrev NY:=[(tq,7)]
abbrev NZ:=[(MW,11),(AR,9),(MD,9),(uC,9),(Il,8),(NV,8),(vs,8)]
abbrev Oa:=0x4e7394a50
abbrev Ob:=0xb6db40b6d
abbrev Oc:=0x4c800128
abbrev Od:=0xb21340a45
abbrev Oe:=[(HW,10),(tJ,10)]
abbrev Of:=0xbefbef
abbrev Og:=0x36dac7
abbrev Oh:=[(CZ,10)]
abbrev Oi:=[(vD,9),(Ct,9),(Au,7),(yK,7),(uQ,7)]
abbrev Oj:=0x139ce31
abbrev Ok:=0xb6d02db6d
abbrev Ol:=0xb6db6db6d
abbrev Om:=0xb2136da45
abbrev On:=0x7fffffffffffffffffffffffffffff
abbrev Oo:=[(Ob,11),(Ok,11)]
abbrev Op:=0xdc0df7dc0
abbrev Oq:=0xfc0ffffc0
abbrev Os:=0xc0c82500
abbrev Ot:=0xf0037dac0
abbrev Ou:=0xffffffffffffffffffffffffffffffff
abbrev Ov:=[(Op,11)]
abbrev Ow:=0xdb6db6
abbrev Ox:=0xc82530
abbrev Oy:=0x134886
abbrev Oz:=0xfbefbe
abbrev OA:=0xc82538
abbrev OB:=0x33ca86
abbrev OC:=[(uC,10),(Ow,10)]
abbrev OD:=[(vD,9),(tY,8),(Dj,8),(BA,8)]
abbrev OE:=[(yM,10),(Ow,10)]
abbrev OF:=0xcf3cf3
abbrev OG:=0x718c3
abbrev OH:=[(xV,8)]
abbrev OI:=0xffffff
abbrev OJ:=0x37dac7
abbrev OK:=[(Oz,11)]
abbrev OL:=[(MR,11)]
abbrev OM:=[(Of,11)]
abbrev ON:=[(tq,9),(Gu,9),(OF,9),(td,7),(ML,7)]
abbrev OO:=0x14a4a52
abbrev OP:=0xe79000e79
abbrev OQ:=0xe79e40e40
abbrev OR:=0x659640019
abbrev OT:=0x8a185e85c85879579289084f78e70d6ca609588547284103482401400
abbrev OU:=0xc71000c71
abbrev OV:=0xe79e40e79
abbrev OW:=0x48c00438
abbrev OX:=0xe31240a41
abbrev OY:=[(OP,10)]
abbrev OZ:=[(OQ,10),(LG,9),(LL,9),(LN,9),(L2,9),(LO,9)]
abbrev Pa:=0x25294a51
abbrev Pb:=[(OP,10),(LR,10),(OQ,10),(OR,9)]
abbrev Pc:=[(OP,10),(LR,10),(OQ,10),(OR,9),(L2,9),(LL,8),(LO,8),(OU,8)]
abbrev Pd:=0x9ce7294631
abbrev Pe:=0xf40f40f7d
abbrev Pf:=0xe79e79e79
abbrev Pg:=0xe31279a41
abbrev Ph:=[(OV,12)]
abbrev Pi:=0x7df01f7df
abbrev Pj:=0xce002518
abbrev Pk:=0x71101d2c7
abbrev Pl:=[(vW,8)]
abbrev Pm:=0x36db6d80
abbrev Pn:=0xbefbc002f
abbrev Po:=B 2039
abbrev Pp:=0xf3137dac7
abbrev Pq:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Pr:=[(uN,11),(vG,11),(we,10),(wg,10),(xO,10),(xP,9),(yB,9),(yM,9)]
abbrev Ps:=0xad6b4a5273
abbrev Pt:=B 2046
abbrev Pu:=[(Cn,11),(CY,11),(C4,11),(uN,11),(Dd,11),(Ds,11),(vG,11),(zD,10),(Ax,10),(we,10)]
abbrev Pv:=0x294a4e739ce73
abbrev Pw:=[(BO,10),(AN,10),(EL,10),(AV,10),(EN,10),(ES,10)]
abbrev Px:=0x294a5294
abbrev Py:=[(Ht,13),(Jb,12),(Kc,12)]
abbrev Pz:=[(IG,11),(Kq,11),(Hl,11),(CY,11),(LA,11),(LE,11),(we,10)]
abbrev PA:=0x52739ce73
abbrev PB:=B 4027
abbrev PC:=[(Mc,12),(Mr,12),(Nv,12),(Jb,12),(Ol,12),(Oq,12),(OI,12)]
abbrev PD:=0x4a5294a52
abbrev PE:=[(MW,11),(zI,10),(AV,10),(xO,10),(xP,9),(yB,9),(Hm,9),(EL,9),(vD,8),(CK,8)]
abbrev PF:=0x2d6ad6b5a5293
abbrev PG:=[(Cp,11),(tq,9),(Gu,9),(OI,12),(xO,10),(yM,9),(OF,9),(v5,9),(Pm,9),(AN,9),(AR,9),(AT,9),(MD,9),(Kz,9)]
abbrev PH:=0x210842108421084210
abbrev PI:=0x2b5ad6b5ad6b4956b3
abbrev PJ:=[(Pn,11),(DT,10),(Ax,10),(AV,10),(EN,10),(FY,10),(Nv,12),(Jb,12),(Kc,12),(uC,9),(yM,9),(yB,9),(wJ,8),(xJ,8),(CK,8),(BC,8),(FB,8)]
abbrev PK:=0x1084210842108421084210
abbrev PL:=0x16b5ad6ad6b294a94a5293
lemma PM:((((((((((j2 s7 s9 ta tb)&&(j2 td s9 tf tg))&&(j2 tm 8456 49798 tp))&&(j2 tq 9496 ts tg))&&((((j2 tx 8488 tz tA)&&(j2 tC tD tE tF))&&(j2 tL 9488 82054 tb))&&(j2 tU tV tW tF)))&&((((j2 tY tZ t4 t6)&&(j2 uC uD uE uF))&&(j2 uI uJ uK uL))&&(j2 uQ 8456 53959 uS)))&&((((j2 uU 9488 86215 tA)&&(j2 vs vt vu vv))&&(j2 vG vH vI vJ))&&(j2 vS vT vU tg)))&&(((((((j2 v5 v6 v7 wc)&&(j2 wj 1304 wk tb))&&(j2 wm wn wo tp))&&(j2 wq wr wt wc))&&((((j2 wA wB wC t6)&&(j2 wJ wK wL t6))&&(j2 wR wn wS t6))&&(j2 xB xC xD tb)))&&((((j2 xV xW xX tg)&&(j2 yB yC yD uF))&&(j2 yM yN yO tF))&&(j2 yW yX yY tg)))&&((((j2 y4 y5 zA uF)&&(j2 zI zJ zK uF))&&(j2 zD Ak Al uF))&&(j2 Ax Ay Az wc))))&&(((((((j2 AC 9272 AD tg)&&(j2 AF AG AH t6))&&(j2 AJ AK AL tg))&&(j2 AN AO AP uF))&&((((j2 AX AY AZ A6)&&(j2 Bg Bh Bi Bj))&&(j2 Bv Bw Bx By))&&(j2 BE BF BG uF)))&&((((j2 BO vT BP uF)&&(j2 Cg BF Ch Bj))&&(j2 Cp Cq Cr Bj))&&(j2 CL CM CN CO)))&&((((j2 CZ C0 C1 vv)&&(j2 C4 C5 C6 vJ))&&(j2 C8 Da Db uL))&&(j2 De Df Dh tF))))&&(((((((j2 Dk Dl Dm CO)&&(j2 Dp wr Dq uL))&&(j2 DF DG DH uF))&&(j2 DT DU DV uF))&&((((j2 ES ET EU uF)&&(j2 FI FJ FK uF))&&(j2 Dd FO FP uL))&&(j2 FY FZ F0 wc)))&&((((j2 Gi DU Gj Bj)&&(j2 Gn C5 Go uF))&&(j2 GI GJ GK A6))&&(j2 GU GV GW A6)))&&((((j2 G1 G2 Ha Bj)&&(j2 Ho Hp Hq uL))&&(j2 Ht Hv Hw Hx))&&(j2 HM HN HO HP))))=true:=by decide +kernel
lemma PN:(((((((((j2 HS HT HU Bj)&&(j2 HX HY HZ uL))&&(j2 Il Im In tF))&&(((j2 Ix Iy Iz vJ)&&(j2 IB IC ID uL))&&(j2 IG IH II vJ)))&&(((j2 IQ IS IT vv)&&(j2 IX IY IZ tF))&&(j2 Jb Jc Jd Je)))&&((((j2 Jz JA JB uL)&&(j2 JS Ak JT vJ))&&(j2 J3 wK J4 tF))&&(j2 J7 J8 J9 uF)))&&((((((j2 Kc Kd Ke Je)&&(j2 Km Kn Ko uL))&&(j2 Ku Kv Kw uF))&&(((j2 KB KC KD uL)&&(j2 KO KP KQ uL))&&(j2 KT AO KU vJ)))&&(((j2 Lc Ld Lf wc)&&(j2 Li Lj Lk uL))&&(j2 Lq Lr Ls uF)))&&((((j2 Lw tZ Lx tF)&&(j2 LA LB LC uL))&&(j2 LG LI LJ t6))&&(j2 LR LS LT uF))))&&((((((j2 tJ L3 L4 tF)&&(j2 Mc Md Me Mf))&&(j2 Mn Mo Mp Bj))&&(((j2 Mr Ms Mt Mf)&&(j2 Mv Mw Mx My))&&(j2 Mz MA MB uL)))&&(((j2 MG MH MI vJ)&&(j2 MO 1304 MP tA))&&(j2 MR uD MS vJ)))&&((((j2 MW MX MY uL)&&(j2 No Np Nq tF))&&(j2 Nv Nw Nx Je))&&(j2 NM NN NO My))))&&((((((j2 NV NW NX tF)&&(j2 Ob Oc Od vJ))&&(j2 Of yN Og My))&&(((j2 Ol Oc Om On)&&(j2 Oq Os Ot Ou))&&(j2 Ow Ox Oy wc)))&&(((j2 Oz OA OB Bj)&&(j2 OF xW OG uF))&&(j2 OI OA OJ By)))&&((((j2 OV OW OX uL)&&(j2 Pf OW Pg Ou))&&(j2 Pi Pj Pk Mf))&&(j2 c9 g4 Pp Pq))))=true:=by decide +kernel
lemma PO:((((((((((a7 s7 0 0 6 di)&&(a7 td 16 17 8 th))&&(a7 tm 0 0 5 di))&&(a7 tq 16 18 8 tu))&&((((a7 tx 16 18 8 tu)&&(a7 tC tH tI 10 tG))&&(a7 tL 0 0 6 di))&&(a7 tq 528 561 8 tO)))&&((((a7 tU 16912 19024 9 tX)&&(a7 tY 16 16 7 t7))&&(a7 uC 16912 17968 9 uG))&&(a7 uI 528 528 10 uM)))&&((((a7 uQ 16 18 8 tu)&&(a7 tL 0 0 5 di))&&(a7 uU 16 18 8 uW))&&(a7 uQ 16 16 6 tu)))&&(((((((a7 vs 16 16 9 vw)&&(a7 vs 16 16 9 vx))&&(a7 vs 16 16 9 vy))&&(a7 vs tH vA 9 vz))&&((((a7 tq 16 16 6 uW)&&(a7 vG vL vM 10 vK))&&(a7 vS 528 561 8 vV))&&(a7 td 16 16 7 th)))&&((((a7 v5 16912 17968 9 wd)&&(a7 wj 0 0 5 di))&&(a7 s7 0 0 5 di))&&(a7 wm 0 0 5 di)))&&((((a7 wq wv ww 9 wu)&&(a7 wq 16 16 9 wx))&&(a7 wA 16 18 8 wD))&&(a7 tq 16 18 8 uW))))&&(((((((a7 wJ 16 17 8 wM)&&(a7 wJ vL wQ 7 wP))&&(a7 wR 16 16 6 wT))&&(a7 wq 16 16 9 wW))&&((((a7 wq 16 16 9 wX)&&(a7 wq vL wZ 9 wY))&&(a7 xB 0 0 5 di))&&(a7 vS vL xF 8 xE)))&&((((a7 wq 16 16 9 xI)&&(a7 wq xM xN 9 xL))&&(a7 tY 16 16 6 xR))&&(a7 xV 16 16 6 xY)))&&((((a7 yB tH yF 8 yE)&&(a7 td 16 16 6 xR))&&(a7 yM vL xF 8 yP))&&(a7 tY 16 17 8 t7))))&&(((((((a7 yW 16 17 7 yZ)&&(a7 y4 vL zC 10 zB))&&(a7 zI vL zC 10 zL))&&(a7 td 16 18 8 xR))&&((((a7 tq 16 17 8 t7)&&(a7 tx 16 17 7 tu))&&(a7 zD 16 17 10 Am))&&(a7 zD 16 17 10 Aq)))&&((((a7 zD 16912 20049 10 Ar)&&(a7 wR 16 18 8 wT))&&(a7 Ax tH AB 10 AA))&&(a7 AC 16 16 7 AE)))&&((((a7 AF 16 16 7 AI)&&(a7 AJ 16 16 7 AM))&&(a7 AN tH tI 9 AQ))&&(a7 AX 16 16 9 A7))))=true:=by decide +kernel
lemma PP:((((((((((a7 Bg 16 17 11 Bk)&&(a7 Bg 16 17 11 Bn))&&(a7 Bg 16912 18993 11 Bp))&&(a7 Bg vL xF 11 Bq))&&((((a7 Bg Bs Bt 11 Br)&&(a7 Bv 16 16 12 Bz))&&(a7 xV 16 16 7 AM))&&(a7 BE BJ BK 9 BH)))&&((((a7 BE 16 16 9 BL)&&(a7 BO 528 560 9 BQ))&&(a7 xV 16 17 8 AM))&&(a7 xV 16 18 8 BT)))&&((((a7 wJ 16 17 8 BW)&&(a7 vS 16 17 7 BZ))&&(a7 BE 16 16 9 B8))&&(a7 BE 16 16 9 B9)))&&(((((((a7 BE vL Cb 9 Ca)&&(a7 BO 16 16 9 Cc))&&(a7 Cg 16 16 10 Ci))&&(a7 Cg 16 16 10 Cj))&&((((a7 Cg tH Cm 10 Cl)&&(a7 Cp 16 16 10 Cs))&&(a7 yM 16 16 9 Cu))&&(a7 Cp 16 16 10 Cv)))&&((((a7 Cp 16 16 10 Cw)&&(a7 v5 16 16 9 Cy))&&(a7 uC 16 16 9 wx))&&(a7 uC 16 16 9 CC)))&&((((a7 uC 16 16 9 CD)&&(a7 uC wv CF 9 CE))&&(a7 Cp 528 528 10 CH))&&(a7 Cp 528 528 10 CI))))&&(((((((a7 uC 528 561 8 CJ)&&(a7 CL 16 16 8 CP))&&(a7 Cp Bs CS 10 CR))&&(a7 Cp 528 528 10 CT))&&((((a7 Cp tH CX 10 CW)&&(a7 CZ 16 16 9 C2))&&(a7 C4 16 16 10 C7))&&(a7 C8 16 16 10 Dc)))&&((((a7 De 16 17 8 Di)&&(a7 Dk 528 528 8 Dn))&&(a7 Dp 16912 17968 10 Dr))&&(a7 DF vL DJ 10 DI)))&&((((a7 vS 16 17 8 BW)&&(a7 wA 16 18 8 DQ))&&(a7 DT vL wQ 10 DW))&&(a7 AC 16 17 8 AE))))&&(((((((a7 AC 16 18 8 EA)&&(a7 wJ 528 561 8 EB))&&(a7 AJ 16 16 6 xY))&&(a7 AN 16 16 9 ED))&&((((a7 AN 16 16 9 EE)&&(a7 AN tH EG 9 EF))&&(a7 tq 16 17 7 uW))&&(a7 uC 16 16 9 EI)))&&((((a7 uC 16 16 9 EJ)&&(a7 uC tH AB 9 EK))&&(a7 ES 16 16 9 EV))&&(a7 ES 16 16 9 EW)))&&((((a7 ES 16 16 9 EX)&&(a7 ES vL wZ 9 EY))&&(a7 wJ 528 561 8 EZ))&&(a7 DF tH tI 10 E9))))=true:=by decide +kernel
lemma PQ:((((((((((a7 wJ 16 17 8 FE)&&(a7 vS 16 18 8 FG))&&(a7 FI tH tI 10 FL))&&(a7 Dd vL Cb 11 FQ))&&((((a7 FY vL wQ 10 F1)&&(a7 FI 16912 17969 10 F4))&&(a7 wA 16 18 8 FG))&&(a7 DT 16 16 9 EJ)))&&((((a7 DT 16 16 9 Ga)&&(a7 DT xM Gc 9 Gb))&&(a7 DT 528 528 9 Gf))&&(a7 DT wv Gh 9 Gg)))&&((((a7 Gi 16 16 10 Gk)&&(a7 Gn 16 16 9 wX))&&(a7 Gn 16 16 9 Gp))&&(a7 Gn 16912 19025 9 Gq)))&&(((((((a7 Gn 16 16 9 Gv)&&(a7 Gn wv CF 9 Gy))&&(a7 Gn vL GB 9 GA))&&(a7 GI 16 16 9 GM))&&((((a7 GI 16912 19025 9 GT)&&(a7 GU 16 16 9 GX))&&(a7 G1 16 17 11 Hb))&&(a7 G1 16 17 11 Hc)))&&((((a7 G1 tH tI 11 Hf)&&(a7 G1 BJ Hh 11 Hg))&&(a7 G1 BJ Hh 11 Hi))&&(a7 G1 wv Hk 11 Hj)))&&((((a7 vS 16 16 6 BZ)&&(a7 Ho BJ Hs 10 Hr))&&(a7 Ht 16 17 12 Hy))&&(a7 Ht tH HA 12 Hz))))&&(((((((a7 Ht 16 16 12 HC)&&(a7 Ht wv HE 12 HD))&&(a7 Ax vL DJ 10 HJ))&&(a7 HM 16 16 11 HQ))&&((((a7 HS 16 16 11 HV)&&(a7 HX 16 16 10 Hb))&&(a7 uU 16 16 6 uW))&&(a7 C4 tH Ic 10 Ib)))&&((((a7 tU 16 16 9 Id)&&(a7 uU 16 17 8 t7))&&(a7 Il 16 16 9 Io))&&(a7 Il 16 16 9 vx)))&&((((a7 Il 16912 19026 9 Ip)&&(a7 Il wv Ir 9 Iq))&&(a7 vG 16 16 10 Iu))&&(a7 Ix 16 16 10 IA))))&&(((((((a7 IB 16 16 10 IE)&&(a7 IG 528 528 10 IJ))&&(a7 IQ 16 16 8 IU))&&(a7 IX 16 16 8 I9))&&((((a7 Jb 16 17 12 Jf)&&(a7 Jb tH Jh 12 Jg))&&(a7 Jb wv Jj 12 Ji))&&(a7 Jb xM Jl 12 Jk)))&&((((a7 HX 16 16 10 Bn)&&(a7 vG 16 16 10 Jm))&&(a7 Jb 528 528 11 Jn))&&(a7 Jb 528 528 11 Jo)))&&((((a7 Jb 528 528 11 Jp)&&(a7 AN vL GB 8 Jq))&&(a7 HX vL Jt 10 Js))&&(a7 Jb 16 16 11 Jf))))=true:=by decide +kernel
lemma PS:((((((((((a7 HX 528 528 10 Ju)&&(a7 C4 16 16 10 IE))&&(a7 IG 16 16 10 Dc))&&(a7 Jb 528 528 11 Jv))&&((((a7 HX 528 528 10 Jw)&&(a7 vG 528 528 10 Jx))&&(a7 Jb 16 16 11 Jy))&&(a7 Jz 16 16 10 Hb)))&&((((a7 Jz 528 528 10 JD)&&(a7 Jz 16 16 10 JE))&&(a7 Jz 528 528 10 JF))&&(a7 Jz Bs JK 10 JJ)))&&((((a7 Il 16 16 7 JM)&&(a7 tU 16 16 7 JN))&&(a7 Jb tH Cm 11 JO))&&(a7 JS BJ JV 10 JU)))&&(((((((a7 tY 528 561 8 J0)&&(a7 uU 16 16 7 t7))&&(a7 J3 16 16 8 J5))&&(a7 J7 16 16 8 Ka))&&((((a7 Kc 16 17 12 Kf)&&(a7 Kc tH Kh 12 Kg))&&(a7 Kc tH EG 12 Ki))&&(a7 Kc Kk Kl 12 Kj)))&&((((a7 Km 16 16 10 Kp)&&(a7 Ku 16 16 8 Kx))&&(a7 KB vL KF 10 KE))&&(a7 Kc 528 528 11 KH)))&&((((a7 Kc 528 528 11 KJ)&&(a7 JS 16 16 10 KK))&&(a7 Km 16 16 10 KL))&&(a7 Kc 528 528 11 KM))))&&(((((((a7 C8 16 16 10 KN)&&(a7 KO 16 16 10 KK))&&(a7 Kc 528 528 11 KR))&&(a7 C8 528 528 10 KS))&&((((a7 Kc 16 16 11 Kf)&&(a7 KT 16 16 10 KV))&&(a7 Kc 528 528 11 KX))&&(a7 Kc 16 16 11 Jy)))&&((((a7 vs 16 17 7 KY)&&(a7 Kc Kk K0 11 KZ))&&(a7 wR 16 18 8 K3))&&(a7 Ax vL wQ 10 K4)))&&((((a7 AC 528 561 8 K8)&&(a7 Lc vL zC 10 Lg))&&(a7 Li 16 16 11 Ll))&&(a7 AF 16 17 8 AI))))&&(((((((a7 Lq vL wQ 10 Lu)&&(a7 IG 16 16 10 Lv))&&(a7 Lw 16 16 8 Ly))&&(a7 LA vL GB 10 LD))&&((((a7 LG 16 17 8 LK)&&(a7 LR tH tI 10 LU))&&(a7 ES vL wQ 10 LX))&&(a7 Ho 16 16 11 LY)))&&((((a7 tJ vL wQ 10 L5)&&(a7 Bg vL KF 10 Ma))&&(a7 Mc 16 16 11 Mg))&&(a7 LG 16 16 7 Mi)))&&((((a7 LR 16912 19025 9 Mm)&&(a7 Mn 16 16 10 Mq))&&(a7 Mr 16 16 11 Mu))&&(a7 Mv 16 16 10 Dc))))=true:=by decide +kernel
lemma PT:((((((((((a7 Mz 16 16 10 MC)&&(a7 MG tH MK 10 MJ))&&(a7 MO 16 16 6 MQ))&&(a7 MR 16 16 10 MC))&&((((a7 MR tH Cm 10 MT)&&(a7 MW 16 16 10 MZ))&&(a7 MW 528 528 10 M2))&&(a7 MW 16 16 10 M3)))&&((((a7 MW 16 16 10 M5)&&(a7 MW 16 16 10 Nb))&&(a7 MW 16 16 10 Nc))&&(a7 MW vL xF 10 Nf)))&&((((a7 MW 528 528 10 Ng)&&(a7 MW Nl Nm 10 Nk))&&(a7 LA 528 528 9 Nn))&&(a7 No 16 16 8 Nr)))&&(((((((a7 yW 16 16 6 yZ)&&(a7 tU 16 17 8 Nt))&&(a7 tY 16 16 7 th))&&(a7 Nv 16 17 12 Ny))&&((((a7 Nv Bs NA 12 Nz)&&(a7 Nv BJ NC 12 NB))&&(a7 Nv Nl NE 12 ND))&&(a7 Nv 16 16 11 NH)))&&((((a7 LA 16 16 10 Bk)&&(a7 Nv 528 528 11 NI))&&(a7 NM 16 16 10 MZ))&&(a7 NM 16 16 10 NP)))&&((((a7 NM tH AB 10 NR)&&(a7 Nv 16 16 11 NS))&&(a7 Nv 528 528 11 NT))&&(a7 Nv 528 528 11 NU))))&&(((((((a7 NV 16 16 7 NY)&&(a7 Nv wv Oa 11 NZ))&&(a7 Ob 528 528 10 Oe))&&(a7 Of 16 16 10 Cv))&&((((a7 Of 16 16 10 Oh)&&(a7 Of tH Oj 10 Oi))&&(a7 Ol 528 528 11 Oo))&&(a7 Oq 16 16 11 Ov)))&&((((a7 Ow 16 16 9 Gv)&&(a7 Oz 528 528 10 OC))&&(a7 Ow vL GB 9 OD))&&(a7 Oz 528 528 10 OE)))&&((((a7 OF 16 16 8 OH)&&(a7 OI 16 16 11 OK))&&(a7 OI 16 16 11 OL))&&(a7 OI 16 16 11 OM))))&&(((((((a7 OI tH OO 11 ON)&&(a7 OV 16 17 11 OY))&&(a7 OV 16 17 11 Mq))&&(a7 OV BJ Pa 11 OZ))&&((((a7 OV vL zC 11 Pb)&&(a7 OV Bs Pd 11 Pc))&&(a7 Pf 16 16 12 Ph))&&(a7 Pi 16 16 12 HC)))&&((((a7 v5 16 16 8 Pl)&&(a7 c9 Bs Ps 14 Pr))&&(a7 c9 Kk Pv 14 Pu))&&(a7 c9 BJ Px 14 Pw)))&&((((a7 c9 16912 19025 14 Py)&&(a7 c9 wv PA 14 Pz))&&(a7 c9 wv PD 14 PC))&&(a7 c9 Kk PF 14 PE))))=true:=by decide +kernel
lemma PU:((a7 c9 PH PI 14 PG)&&(a7 c9 PK PL 14 PJ))=true:=by decide +kernel
lemma PV:((((((((((X (Y 0x5104ca348) s7 s7 tc s8)&&(a6 te tc))&&(X (Y 0x8df7de7d78d67d45937927905ce38d38c30b50a388487306205501380) ti td tj te))&&(X (Y 0x8e08df8de8d78d65935128107ce78d5cc34a308407386345302401380) tk td tj te))&&((((a6 tr tn)&&(X (Y 0x8e08df8d78d45138d080f7ce5cd4cb50a4c93482c41433c2241) tv tq tj tr))&&(X (Y 0x8df8de7978d45d35128d080f7ce78d38b5ca5093484073c64c44832c2181) tw tq tj tr))&&(a6 ty tn)))&&((((X (Y 0x8e07978d28d180f78e5cd50b5094873861851832423c13c0) tB tx tj ty)&&(X (Y 0x8e18e085f8dd7db79a8187557536cb6886075465c54c34820c1500) tJ tC tK tj))&&(X (Y 0x407204381) tL tL tc tM))&&(X (Y 0x40f3ce2892483872841030c2401) tN tL tc tM)))&&((((X (Y tR) tP tq tQ tc)&&(X (Y 0x71965064e68d70a6886473441c21c1) tS tL tQ tM))&&(X (Y 0x89088e78d7ca7883073441c21c1040) tT tL tQ tM))&&(X (Y uB) uA tY tc tc)))&&(((((((X (Y 0x7de81c79a7197d88955545935128107cf78e70d68a6496084873443833c2401380) uH uC tQ tc)&&(X (Y 0x8e275c5d6450144) uN uI uO tQ))&&(X (Y 0x3ce2032421c1) tm tm s8 tn))&&(a6 uR s8))&&((((X (Y 0x3c9348387306081) uQ uQ uT uR)&&(X (Y uZ) uX uU uY uV))&&(X (Y vo) vm uQ vn ty))&&(X (Y 0x85f85e85040f7ce38c78a3c8307344343382401380) vp tL tn tM)))&&((((X (Y 0x84f80e78d1c6040) vq tm tn tn)&&(X (Y 0x84f80e7cd) vr tm tn tn))&&(a8 tn b8 uR))&&(a8 tn b9 uT)))&&((((a8 tn cV uY)&&(a8 tn cW vn))&&(X (Y 0x8e144f78d2c98073861432428413c0) vB vs uO tn))&&(X (Y 0x8df7d78d67d45937927905ce48d50a508387205501380) vC s7 uO s8))))&&(((((((X (Y vE) vD tq a3 a3)&&(X (Y 0x8e081e8d78d47928cf5ce80d5cc44b7893485c71c65034824412c0) vF uQ uO tn))&&(X (Y vQ) vN s7 vO s8))&&(X (Y 0x59371068e64d34a388407344382401) vR s7 vO s8))&&((((X (Y vX) vW vS tn vO)&&(X (Y 0x71b6da7166d46934d050f4ce3cd64a3c84c73444c31c21c1) vY tY tn tc))&&(X (Y v4) vZ td tn s8))&&(X (Y wf) we v5 uO tn)))&&((((X (Y 0x8e18df7db7da75875775585461274f6ce68d60c3097885c75435024812c0) wg vs uO tn)&&(X (Y wh) tS tL tn tM))&&(X (Y 0x71b7166d465340f3ce2882042831c1) wi s7 tn s8))&&(X (Y vQ) vN s7 a3 a3)))&&((((X (Y 0x71b6d97166d46534ce58d34a4095083874c4583501) wl s7 a3 a3)&&(X (Y 0x6da6d959458a5094c82842031c2) wp wm a3 a3))&&(X (Y wy) wq wq s8 tn))&&(X (Y 0x54f50e4cd) wz tm tn tn))))&&(((((((a6 uR tn)&&(X (Y 0x6996d669565455354f50e4cd38a5093444c31c2) wE wA wF uR))&&(X (Y 0x3483c2241) tm tm wG tn))&&(a6 wH wG))&&((((X (Y wO) wN s7 a3 a3)&&(X (Y wh) tS tL a3 a3))&&(X (Y 0x6d965651365261048f4ce68a5094c71c66444c31c2) wU wR a3 a3))&&(X (Y 0x3ce3c93482473431c21c1) tm tm wV tn)))&&((((a8 wV cX wF)&&(a8 wV cZ wH))&&(a8 wV dg wI))&&(a8 wV b3 tr)))&&((((X (Y xA) tN tL tM tM)&&(X (Y wy) wq wq wG wV))&&(X (Y 0x69971669465359050e38d588407204502381) vN s7 tQ s8))&&(X (Y 0x69969671459371068e64d38a388507204382501) vR s7 tQ s8))))=true:=by decide +kernel
lemma PW:((((((((((X (Y xH) xG vS vO tQ)&&(X (Y xH) xG vS tQ vO))&&(X (Y xK) xJ wJ a3 a3))&&(X (Y xA) tN tL a3 a3))&&((((a8 a3 b3 tn)&&(a8 a3 cX tc))&&(a8 a3 b8 s8))&&(a8 a3 cY wV)))&&((((a8 a3 b9 tM)&&(a8 a3 cZ wG))&&(a8 a3 cU vO))&&(a8 a3 dg tQ)))&&((((X (Y 0x8e185f7dd8dc85b85a6d97986977d56937527d078f74e60d5ca5494c8487285144103402701400) xO wq a3 a3)&&(X (Y 0x7577144ca6487445c22c1) xP vS xQ tQ))&&(X (Y 0x75c7197567146d365058e50d58b5092883872852845830c2401) xS tY a3 a3))&&(X (Y xU) xT tL a3 a3)))&&(((((((X (Y 0x75171064d) xZ xV a3 a3)&&(X (Y 0x71b7197157145936d064e54d34a389248407) x3 s7 a3 a3))&&(X (Y 0x6da5542842031c1) yA wm a3 a3))&&(X (Y yH) yG td a3 a3))&&((((X (Y 0x5d65545524503ce3cc1c62852031821c1) yI td a3 a3)&&(X (Y 0x5d45135d04cd38b50a3484074c44422c1) yJ tL a3 a3))&&(X (Y yL) yK tL a3 a3))&&(a6 yQ tM)))&&((((X (Y 0x8e08df8dd7d98d080f7ce74d38b68a6493452c41431c2) yR tq tK yQ)&&(X (Y 0x75b6da6997566d469365050d38b34a5093454c44c31c2) yS tY tK yQ))&&(X (Y 0x8e081f7dd8db81a6998d68548137d074e6cd68a6483473454c44c31c21c1) yT tY tK yQ))&&(X (Y yV) yU xB tQ tQ)))&&((((a6 yQ tQ)&&(X (Y 0x8df7dd8db8d68558147d074f6ce38b68a5096442c31c2) y3 yW tK yQ))&&(X (Y 0x8d184f80e7cd) zD y4 tK tK))&&(a6 te s8))))&&(((((((X (Y 0x79d79a8d87977947928d180f78e74d68b6895086073c65c5503482181) zE tx tj te)&&(X (Y 0x8e075a7d97988d78d68155935527ca7897486876446035c2481) zF wA tj ty))&&(a6 zG s8))&&(X (Y 0x8e081f8de79d7da8d98188d68147d379275068e64d60c30b2ca348407386) zH td tj zG))&&((((X (Y 0x8e081f8de81d7db7da69961779469381251174f8ce5cd50b609788487506205683802501) zD zI zM tj)&&(X (Y 0x44b3c9348387081) tx tx uT uR))&&(a6 zN s8))&&(a6 zO wG)))&&((((X (Y zQ) tx tx zP zO)&&(X (Y zU) zS td zT zR))&&(a6 zM tM))&&(X (Y 0x75068f44e3cb64a4493482473452c41431c21c1) zV tq zW zM)))&&((((a6 zX s8)&&(X (Y 0x3cb449348387143081) tx tx zW zX))&&(X (Y 0x69975044e64d68a6484473451441c21c1) zY tL uO tM))&&(a8 zW cU zZ))))&&(((((((a6 zZ tK)&&(a8 zW cY Ai))&&(a6 Ai zM))&&(a8 zW b3 Aj))&&((((a6 Aj uT)&&(a8 zW b8 An))&&(a6 An zN))&&(a8 zW cX Ao)))&&((((a6 Ao zP)&&(a8 zW cZ Ap))&&(a6 Ap zT))&&(a6 zW uO)))&&((((X (Y 0x75c71b6da71969869771671559361250b68a609688487506205683501) As wR At zG)&&(X (Y 0x5d050e4cd40b2ca348387144081) Au tL s8 tM))&&(X (Y yL) yK tL s8 tM))&&(X (Y 0x75068e64d38b2ca3451441c2) Av tL uO tM))))=true:=by decide +kernel
lemma PX:((((((((((X (Y 0x6976d55547506ce68d38b5ca2c95475042c2241) Aw tL uO tM)&&(a6 At s8))&&(a6 At uO))&&(X (Y 0x71b7166d465351050f3ce4cd34a4c83444c31c1) wi s7 tc s8))&&((((X (Y zU) zS td tc s8)&&(X (Y 0x45044e2ca2c8387285284142401) xT tL tc tM))&&(X (Y AS) AR AN s8 tc))&&(X (Y AU) AT AN s8 tc)))&&((((X (Y 0x89f7de79c89b6d97d87967946937928107cf78e60d5895087074065044c3482181) AV wq a3 a3)&&(X (Y 0x65671469340e40d68a648707404382341) AW vS s8 vO))&&(X (Y Bb) Ba tY te yQ))&&(X (Y 0x8a089f65671469368a6487078848027c1) Bc vS s8 vO)))&&((((X (Y Bb) Ba tY s8 tM)&&(X (Y 0x89f8945935127d07ce48d34a788407386484302181) Bd tY s8 tM))&&(X (Y 0x81f89d81c7db6d96d66546535117104cf40e64d64a3483852842031c1) Be AF s8 tc))&&(X (Y 0x8a081f89d81c81b6da7d168f70e34a6483852842031c1) Bf AF s8 tc)))&&(((((((a8 s8 b9 zN)&&(a8 s8 cP Bl))&&(a6 Bl s8))&&(a8 s8 cU Bm))&&((((a6 Bm s8)&&(a8 s8 cV Bo))&&(a6 Bo s8))&&(a8 s8 cW zG)))&&((((a8 s8 cX te)&&(X (Y 0x8e286075c6da5d65544503ce2852031c1180) Bu Bg tn s8))&&(X (Y BB) BA xV s8 tc))&&(X (Y BD) BC wJ a3 a3)))&&((((X (Y BN) BM td vO s8)&&(X (Y 0x7144ca6485c47422c1) BE BE tc s8))&&(a6 zP tc))&&(X (Y BB) BA xV uR zP))))&&(((((((X (Y 0x5d45934d15104cd34b44a4485074043422c1) BR xB tQ s8)&&(a6 BS tQ))&&(X (Y BB) BA xV BU BS))&&(a6 BV vO))&&((((X (Y BY) BX wJ BV BV)&&(X (Y BY) BX wJ ty tr))&&(X (Y B6) Av tL tn tM))&&(X (Y 0x75a7567146935104ce58d50b58a4c82052841c2) B7 s7 tn s8)))&&((((a8 tn cP BU)&&(a8 tn cU BV))&&(a8 tn cX ty))&&(X (Y 0x75a7567146936125104ce58d48c50b58a4c84874862052841c2180) Cd td tn s8)))&&((((X (Y 0x59371068e64d60c34a388407306344382401300) Ce td a3 a3)&&(X (Y 0x75a75975875775659369064e60d5cc34a388407306345382401300) Cf td a3 a3))&&(a6 BU xQ))&&(a6 ty tc))))&&(((((((a8 tn cY tr)&&(a8 tn dg Ck))&&(a6 Ck tQ))&&(X (Y 0x75c6d95d66157544d149060f60e3cb4ca3c96483c73865855842837022410c0) Cn Cg uO tn))&&((((X (Y Co) we v5 tn tn)&&(X (Y 0x5d054f50e4cd40b2ca3c9348387144081) Ct tq s8 tM))&&(X (Y 0x75c6995d054f50e4cd40b2ca3c9348387144081) Ax wq a3 a3))&&(X (Y 0x6da6d96965545536ca5484c76444c31c21c1) Cx vS vO tQ)))&&((((X (Y Co) we v5 vO vO)&&(X (Y wf) we v5 tc vO))&&(a6 uT tM))&&(X (Y 0x55144f50e4cd50b3894c53431c2) Cz tx BU zO)))&&((((X (Y v4) vZ td ty te)&&(X (Y 0x5543ce2842031c1) CA s7 tn s8))&&(X (Y 0x5542482842030c21c1) CB xB tn s8))&&(X (Y yV) yU xB tn s8))))=true:=by decide +kernel
lemma PY:((((((((((X (Y CG) zD uC tc tn)&&(X (Y 0x55150b3894c53431c2) yM yM wV s8))&&(X (Y 0x75b6997566d569465355145050f54e4cd3cb2ca5494c82473451444c31c21c1) zD uC wV tn))&&(X (Y CG) zD uC a3 a3))&&((((X (Y 0x75c6da6d95d054e50d40b2ca3893482472851442031c20c1) CK wJ a3 a3)&&(X (Y zU) zS td a3 a3))&&(X (Y 0x6d96d66946534cf50e4cd3ca388347204203501) CQ xB wG s8))&&(X (Y CG) zD uC uO tM)))&&((((X (Y CU) zV tq a3 a3)&&(X (Y 0x75a75775659369169064a5c8447345144382401) CV tY a3 a3))&&(a8 a3 cP xQ))&&(a8 a3 dh uO)))&&((((X (Y 0x8a08de7dd89c8db75a6d97176568958146537528117cf78e70d44b5ca6095887472c6585483282181) CY Cp a3 a3)&&(X (Y vE) vD tq wV tM))&&(X (Y 0x75a75769465361244e2052c21c1180) C3 CZ uO wV))&&(X (Y 0x8e18dd85b7da8578d58546d35528cf74e5cd54c3097886075034c24812c0) Dd C8 uO tn)))&&(((((((X (Y 0x5104ca3485c44422c1) Dj tY s8 tc)&&(X (Y 0x71a7176d669465361245040f44e2c82042832c21c1180) Do Dk tn s8))&&(X (Y 0x85f7dd8dc79b85a6997586d76d37927d078f74e5cd54c40b4ca3094886073062c52c4283142701400) Ds Dp uO tn))&&(X (Y DA) Dt tq Du ty))&&((((X (Y 0x81f81e71a71969889080f7ce78d70a6896486073443c33824013c0) tP tq Du ty)&&(X (Y 0x7de7dc7198907ce78d34a708644602181) DB tL tQ tM))&&(X (Y DE) DC tL DD tM))&&(a6 Du tQ)))&&((((a6 Du DD)&&(X (Y 0x8606da2482842030c21c1180) DK DF Du Du))&&(X (Y 0x8e28e186085f81e8dc7db79a8187175d66d56d368b6085875465c55c44c34820c1500) DL tC DM tj))&&(a6 DN vO)))&&((((X (Y 0x6566ca548207684203501) Cx vS DO DN)&&(a6 DP tQ))&&(X (Y 0x69958a4c8507081) vS vS DO DP))&&(a6 Ck tn))))&&(((((((X (Y 0x58a5094c85472842031c2241) wA wA DO Ck)&&(X (Y DS) DR vS tQ vO))&&(a6 DO tQ))&&(X (Y DX) wq Ax yQ At))&&((((X (Y 0x69958a5494c8507081) DT DT DP DO)&&(X (Y 0x6da69958a5094c85475844c3542501) DT DT Ck DO))&&(a6 DY tc))&&(X (Y zQ) AC AC BS DZ)))&&((((X (Y xK) xJ wJ DP Ck)&&(X (Y 0x71b7197166d465351040e58d40a509408387284583401) wl s7 tQ s8))&&(X (Y 0x6d971070e6cd34a6c86443c2241) EC tL tQ tM))&&(a8 tQ cX DY)))&&((((a8 tQ cZ DZ)&&(a8 tQ dh BS))&&(a8 tQ b8 DP))&&(X (Y 0x3ce2842032421c1) tq tq DZ wI))))&&(((((((X (Y 0x59555359058f58e54d34a3c95482474c43431c2) EH wj tQ tn)&&(a8 tQ cY wI))&&(a8 tQ b3 Ck))&&(X (Y EM) EL uC tQ tQ))&&((((X (Y 0x89f7de85c89b89a6d97d86968556937928507cf78e60d58a5494c8487284103402701400) EN wq a3 a3)&&(X (Y 0x6da6d959458a5094c84874862842031c2180) EO wR uR Bl))&&(X (Y 0x71b6d971665469361268a7096486076062042831c2180) EO wR BV Bl))&&(a6 wF tc)))&&((((X (Y EP) Dt tq uY wF)&&(X (Y 0x81e81b81a85885080f78e6cd68a6073c6184203381380) EQ tq vn zM))&&(X (Y 0x8a179c85889084f78e70d6ca3896c8607386284103182401400) ER tq tn tQ))&&(X (Y EP) Dt tq a3 a3)))&&((((X (Y 0x8a18a06da8186ca7092888866c46c3242840) ES ES tQ tn)&&(X (Y BN) BM td DM te))&&(X (Y wO) wN s7 s8 s8))&&(X (Y 0x89080e7cd64a688707344382401) E7 wJ DM te))))=true:=by decide +kernel
lemma PZ:((((((((((X (Y 0x7de81c79a69981889080e7cd78a288707406784602181) E8 wJ DM tr)&&(X (Y DA) Dt tq DM tr))&&(a6 DM tQ))&&(X (Y 0x8607de81c6da65878a6092481c67c46430c21c1040) DK DF Fw DM))&&((((X (Y 0x6d95532475844c35020c1) Fx vS Fy DN)&&(X (Y xU) xT tL tM tM))&&(a6 Fz tM))&&(X (Y 0x75c75b7557537116d054d2475c55844c30c1) FA xV Fy Fz)))&&((((X (Y FC) FB wJ Fy Ck)&&(a6 FD s8))&&(X (Y 0x75c6d95d45d054e50d68b2ca7096482476451446837020c1) CK wJ Fy FD))&&(X (Y 0x75c75b7596d65945934cb4ca5896485875855842837020c1) FH vS Fy FD)))&&((((X (Y 0x75b75a7596577566956d068e64d38b5ca2c95075442c2241) FM tY tK yQ)&&(X (Y 0x81e81d8da8d88d78d68155545935127ca7897486876446035c2481) zF wA tK ty))&&(X (Y 0x85e85d8db8d88d78d68545935127ca7897486c76446035c2481) FN wA tK ty))&&(a6 tK uO)))&&(((((((X (Y 0x8e18a071a6d76967555946536122c9288) FR Dd FT tK)&&(X (Y 0x8a185c7db89a6d98507ce6cd34a3892484076446830c2701) FU wJ Fw tr))&&(X (Y 0x86085f85b8598568157d46d368a507644242541) FV wA Fw ty))&&(X (Y 0x8a189b81a8998588166d469264a4c94c8207506684203502) FW wR Fw zG))&&((((X (Y EM) FX tq DD tM)&&(a6 Fw DD))&&(X (Y EM) wq FY F2 Fw))&&(X (Y 0x8a186081f7dd7dc6998978558147d388b2ca8497c8807144081) Ax FY zX Fw)))&&((((X (Y 0x75c75b75a7597176966d57146d05ce58d68a3896885475042c2241) FB wJ DP FD)&&(X (Y 0x75c71b75a7596d671451370b68a5096882872852845837020c1) FH vS DP FD))&&(X (Y F3) Fx vS tQ tQ))&&(X (Y 0x75454b6c8585283702) FI FI F5 DP)))&&((((X (Y 0x58a5494c8507081) wA wA BU uR)&&(a6 DY tQ))&&(X (Y xH) F6 wA BV DY))&&(X (Y 0x71b6da6d66d56947136d068e54d4ca5885074c4583502) F7 s7 a3 a3))))&&(((((((X (Y xH) DT DT tc tn)&&(X (Y 0x6da5542842032421c1) DT DT s8 tn))&&(X (Y 0x6da6d96965546ca5494c82476444c31c21c1) DT DT wV tn))&&(X (Y 0x6da6d958a5094c85472842031c2241) DT DT xQ tn))&&((((X (Y DS) DT DT wG tn)&&(X (Y 0x6da5542482842030c21c1) Gd vS vO vO))&&(X (Y xH) DT DT tQ vO))&&(X (Y 0x69958a5494c8507486081) Gi Gi wV tc)))&&((((X (Y 0x6da69958a5094c85474865844c3542501480) Gi Gi wG tc)&&(a6 Bm vO))&&(X (Y 0x64a688707344382401) wJ wJ Gl uR))&&(X (Y BD) BC wJ DN Ck)))&&((((X (Y CU) zV tq vO tQ)&&(X (Y 0x75c75070e64d2c82052841421c1) Gm tL vO tM))&&(a8 vO b3 BV))&&(a8 vO b8 Bm))))&&(((((((a8 vO b9 Gl)&&(a8 vO cX DN))&&(X (Y Gr) DF Gn s8 vO))&&(X (Y 0x86055454f50e4cd48c2032421c1180) Gs vs s8 tn))&&((((X (Y 0x8606da284203242180) ES ES s8 tn)&&(X (Y EM) FY wq a3 a3))&&(X (Y zQ) Gu tq tM tM))&&(X (Y Gr) DF Gn tn tM)))&&((((X (Y 0x44f3ce2c92051432421c1) Gw tm s8 tn)&&(X (Y 0x44f3ce2c9205284143242) Gx wj s8 tn))&&(X (Y 0x8a185e89d79c7db85a6d96d87d17906ce60d38b34a389448407446685644683742701740) DK Gn vO s8))&&(X (Y CU) zV tq tn tc)))&&((((X (Y 0x75c75145068e64d68b38a6453441c2) Gz AJ tn tc)&&(X (Y Gr) DF Gn DD tn))&&(X (Y GG) GE uC GF tM))&&(X (Y GH) DF Gn GF tM))))=true:=by decide +kernel
lemma Qa:((((((((((X (Y 0x8a185f7de89d79c7db85a6996d87d17906ce60d2c9448747446285283402701400) DK Gn GF tM)&&(X (Y GO) GN GI GF tn))&&(X (Y GQ) GP GI GF tn))&&(X (Y Gr) DF Gn vO s8))&&((((X (Y GR) GE uC vO tQ)&&(X (Y vE) vD tq xQ tQ))&&(X (Y 0x75a75975669465369064e5cd38b2ca348407) GS s7 xQ s8))&&(X (Y GO) GN GI tc xQ)))&&((((X (Y GQ) GP GI tc xQ)&&(X (Y GH) DF Gn tQ tn))&&(X (Y F3) Fx vS vO vO))&&(X (Y 0x65661555451050f6ca5473c6684203501380) GY GU tQ vO)))&&((((X (Y 0x8a185e89d75c7da7588578147d379170e6cd60b4495c87472c6285242181) GP GI tQ tn)&&(X (Y GZ) ES ES vO tn))&&(X (Y 0x81c89080e7cd34a648784602181) E8 wJ a3 a3))&&(X (Y 0x8a189f7dc89b89a6588507ce78d6ca6086473446431c21c1040) G0 wJ a3 a3)))&&(((((((a6 BV tn)&&(a8 vO cV Hd))&&(a6 Hd DD))&&(a8 vO cW He))&&((((a6 He GF)&&(a6 DN tc))&&(a8 vO dg DM))&&(a6 DM vO)))&&((((X (Y 0x8a186089f85e89d75c71a8575d67d46d35928117cf78e70d60b5894882c72c51445c34427412c0) Hl Cp a3 a3)&&(X (Y 0x8986ca846684203800) ES ES wV tn))&&(X (Y 0x8a185e79c85b89a8188976d681579485371281178f70e6cd68b6095884874c54c45c3542501500) DL yM a3 a3))&&(X (Y 0x8a189e81c71b6da8588976d679581485371281178f70e6cd68b4ca5495c8607506585483282181) Hm yM a3 a3)))&&((((X (Y F3) Fx vS a3 a3)&&(X (Y 0x86085284f80e78d54c3c93485072463434824811c0) Hn uQ wV tn))&&(X (Y GH) DF Gn wV s8))&&(X (Y 0x79354f50e4cd48c8473c6203801380) Gs vs wV tn))))&&(((((((a8 wV cW Hu)&&(a6 Hu wV))&&(a6 wF wV))&&(a6 wI wV))&&((((a8 wV b8 FD)&&(a8 wV cU HB))&&(a6 HB vO))&&(X (Y 0x8606da5542842032421c1180) Ht Ht wG wV)))&&((((X (Y 0x8e075a7576946536122052c21c1180) HF tC HG tj)&&(X (Y 0x75c6996976d66556545535ca5486476454c44c31c21c1) HH vS HB Ck))&&(X (Y 0x6996d655468a5494c82476444c31c21c1) F6 wA HB Ck))&&(X (Y 0x75a75975669064e5cd38b2ca507) GS s7 wV s8)))&&((((X (Y 0x75b7566d469351050e38b4ca5093454c31c2) HI s7 wV s8)&&(a6 HB wV))&&(X (Y 0x89f7dc7977d68d475381248b4ca5c8707506685602581280) HK tC HL tj))&&(X (Y 0x8606da55489080f84e7cd2842032421c1) HR HM zM Fw))))&&(((((((X (Y 0x75c6d95d671455354b2ca6c82475c51442c37422c1) BE FI FD Fy)&&(X (Y 0x85f75b75a6d87576d469361280b7c97882478c67857c38c20c1800) HW tC tr tj))&&(X (Y 0x44e2c82052841421c1180) Ia uU tn s8))&&(X (Y tR) tP tq tn tM))&&((((X (Y If) Ie tU tn tn)&&(a6 zN tM))&&(X (Y uZ) uX uU Bo DY))&&(X (Y Ih) Ig tL s8 tM)))&&((((X (Y 0x7de89088e78d34a7c8407386784302181) Ii tL s8 tM)&&(X (Y 0x89080e78d407406204381380) Ij tL GF tM))&&(X (Y 0x8a07de89d81c7d979175044e38d38c38b64a3481c6305204181) Ik AJ s8 tc))&&(X (Y 0x89080e78d1c6040) Ij tL a3 a3)))&&((((X (Y DE) DC tL a3 a3)&&(a8 s8 b3 uR))&&(a6 zG GF))&&(X (Y 0x8e044e2c82052841421c1180) Is Il tn s8))))=true:=by decide +kernel
lemma Qb:((((((((((X (Y 0x8e075c75070e64d60c2c82052841421c1180) It Il tn s8)&&(X (Y 0x8e08df7de8d55d35528117cf78e48d2c72463453c33824413c0) tC yM s8 s8))&&(X (Y Iw) Iv vG tn s8))&&(X (Y 0x8603ce2482842030c21c1180) IF Il tn s8))&&((((X (Y IL) IK IG tn tn)&&(X (Y IN) IM Gn tn tn))&&(X (Y IL) vB vs tn tn))&&(X (Y 0x8e08df8dd7da7998188d080f7ce78d74a6896486073451443833c2401380) IP tq tn tM)))&&((((X (Y yH) yG td tn tc)&&(X (Y 0x75c7577156936125d155040f4ce38d48c54b5ca2894c8207486144103081) IV IQ tn tn))&&(X (Y 0x8e28dd89c7d975145064d78c78b30a6453441c0) IW AJ tn tc))&&(X (Y 0x81e8dd89c79a7d969838c080) Ja IX tn tn)))&&((((a6 uT tn)&&(a6 uY tn))&&(a6 vn tn))&&(X (Y Iw) Iv vG s8 tn)))&&(((((((X (Y 0x8e081189044e7cd78c30b34a2c84073867857c4142881800) Is Il DD s8)&&(X (Y EP) Dt tq GF tM))&&(X (Y AU) AT AN a3 a3))&&(X (Y Ih) Ig tL a3 a3))&&((((X (Y Jr) tT tL a3 a3)&&(X (Y GH) DF Gn tc vO))&&(X (Y uZ) Il Il tc s8))&&(X (Y BD) Gn Gn wV s8)))&&((((X (Y 0x78d8473c6203801380) vs vs wV tn)&&(X (Y IL) IK IG wV wV))&&(X (Y 0x81e7d78d57945d38128117cf78e48d38b3895073863c53c32425413c0) tC yM wV s8))&&(X (Y Iw) Iv vG uO wV)))&&((((X (Y JC) HF yM tn s8)&&(X (Y 0x89d8d189080e7cd38b68a3456441c2) IM Gn tc tn))&&(X (Y IN) IM Gn s8 s8))&&(X (Y JG) Jz Jz vO s8))))&&(((((((X (Y JG) Jz Jz tQ tc)&&(X (Y JG) Jz Jz DD tn))&&(X (Y JG) Jz Jz uO GF))&&(X (Y JC) HF yM a3 a3))&&((((X (Y 0x75c6988d789581479375170f68e60d54b5ca2894c8507506144103081080) JH yM a3 a3)&&(X (Y B6) Av tL a3 a3))&&(X (Y 0x89f89c7997d88907ce78d70a648607344382401380) JI tL a3 a3))&&(a8 a3 cW GF)))&&((((a8 a3 cV DD)&&(X (Y 0x89f89e89d7dc79975171064d74c74b64a707746445344401440) JL AJ a3 a3))&&(X (Y tR) tP tq a3 a3))&&(X (Y CG) zD uC tn tc)))&&((((X (Y 0x75b7576d565361244f2c9143) JP IQ tn tn)&&(X (Y 0x75b7576d569361238d3cb449348207306143081) JQ IQ tn tn))&&(X (Y 0x75a7597576d669465361245044d38c38b30a4093484473062052831c22c1180) JR Dk tn s8))&&(X (Y JX) JW AN tn tc))))&&(((((((X (Y JZ) JY tq GF tc)&&(X (Y zU) zS td ty te))&&(X (Y J2) J1 tY ty te))&&(X (Y 0x8db8d68558147d37506cf68e64d38b2ca5093451444c31c2) y4 uC tn tc))&&((((X (Y 0x8e185f79d8dc85b85a6587d078e74d6cc30b2ca6092481c63451446430c21c1040) J6 J3 tn tc)&&(X (Y If) Kb J7 tn tn))&&(a6 vn GF))&&(X (Y Kr) Kq Km GF tn)))&&((((X (Y 0x8a171b89084f80e78d70a6c9688607103040) Ks tq GF tc)&&(X (Y 0x75a7597566946536905cd38b64a3484075c44422c1) Kt tY s8 tM))&&(X (Y 0x81f85e85d81b6da8188177d579461354f3ce6cd44c5cb4497482c75c34427412c0) Ky Ku GF s8))&&(X (Y 0x8a189d75c85145074f7cd7cc7cb78a6093071c53446431c0) Kz AN a3 a3)))&&((((X (Y 0x89f81e88a8087c7786344302401380) KA uU GF wV)&&(X (Y If) KG KB GF GF))&&(X (Y KI) C8 C8 s8 tn))&&(X (Y 0x8e08df81d79a8d97587978d68157545d37927d078f74e68d3cb64a6093484073865c44832c2181) zI uC xQ tn))))=true:=by decide +kernel
lemma Qc:((((((((((X (Y Kr) Kq Km tc xQ)&&(X (Y CG) zD uC vO tQ))&&(X (Y GR) GE uC wV tn))&&(X (Y GR) GE uC DD tc))&&((((X (Y 0x8e17de8dc85074f30b7ca6093457846431c0) KW KT DD tQ)&&(X (Y KI) C8 C8 wG wV))&&(X (Y JX) JW AN a3 a3))&&(X (Y 0x8e181e85d8db79a8188d78558147937516cf68e60d3cb449348387386143081080) HW yM a3 a3)))&&((((X (Y GG) GE uC a3 a3)&&(X (Y IL) vB vs a3 a3))&&(X (Y J2) J1 tY a3 a3))&&(X (Y Bb) Ba tY a3 a3)))&&((((X (Y 0x81f7de89d81b6da7587d76167955546d361270b58a6095c87472c6585483282181) AV Ax K1 HB)&&(X (Y DX) wq Ax DN HB))&&(X (Y 0x75c6d96576d66955ca548687685204203501) HH vS Fy DP))&&(X (Y 0x6da6996d668a4c8644542241) F6 wA Fy Ck)))&&(((((((X (Y 0x69865461269064f60e50a4c92482473c64841c3182) K2 wj wV tn)&&(a6 FD wV))&&(X (Y 0x75c6da69965865761661571465371248b58a709288607706585283701) As wR Fy FD))&&(X (Y 0x8df8da7988546d37927cb7896084875c32c27412c0) xO Ax K5 Fy))&&((((X (Y 0x8d18907cd) K6 xV K1 Fz)&&(a6 Fz tc))&&(X (Y 0x8a189f8958948507ce54d2482842030c21c1) K7 tY K1 Fz))&&(X (Y La) K9 AC K1 Fz)))&&((((X (Y 0x8e18d78d65d58547d25d054e48d48b4ca3093481c64c53431c1) Lb td tc s8)&&(a6 K1 tc))&&(X (Y La) Lh Lc Fz K1))&&(X (Y 0x59351289080e7cd78c34a308407386344302401380) Lm td Du te)))&&((((X (Y 0x81e89c81a7d969659469359279058e50d4c87074064c4482181) Ln wJ Du te)&&(X (Y 0x89f89e89d7dc79b6d96d66d34d24d149044f74d44a747446185403701400) Lo AF Du ty))&&(X (Y DE) Lp tY Du yQ))&&(X (Y 0x8a07de71a71969871669465361240e40d38c78a7c8887806404382341300) AT Lq te Du))))&&(((((((X (Y 0x8de75860b64a6887072c67857c4802881140) IM DF ty Du)&&(X (Y Lz) Lq AN a3 a3))&&(X (Y AS) AR AN a3 a3))&&(X (Y 0x8605543ce2482842030c21c1180) LE LA tc tc))&&((((X (Y 0x8e25928d088e78d48a5c85874842c2181) LF tL DD tM)&&(a6 LH DD))&&(X (Y LM) LL AC LH Fz))&&(X (Y 0x8d189084f78d1c6040) LN AC LH Fz)))&&((((X (Y LP) LO uU LH Fz)&&(X (Y 0x8e285e5955928d088e84d78c48b54a5c85872c65444822c1240) LQ uU LH Fz))&&(X (Y 0x85e85c79889084f78e70d6c86073c6283182401400) ER tq Du ty))&&(X (Y 0x89b71a8998588166d4713592709588687506204683502) FW wR Du zG)))&&((((X (Y LW) LV tq DD tM)&&(X (Y GZ) ES ES Fw Du))&&(X (Y 0x8a18606da8588d675559250b68a709688806585284103702880) LZ Ho He Fw))&&(X (Y 0x8e18e08de81d79b8da8587978d58548128d184f80e78d74b6c96886075c5543502481) L0 tx tj te))))&&(((((((X (Y 0x8e079d8da7988d76948d28d180f78e74d68b6095c85074854832423c13c0) L1 tx tj ty)&&(X (Y 0x8e185e85d79b8586d57928d084f78e74d6ca6095c8547285484103142401400) L2 tq DD tc))&&(X (Y JZ) JY tq DD tM))&&(a6 tj DD))&&((((X (Y 0x8a171b8185957548d254b6c88462c5283202180) HK tJ L6 tj)&&(X (Y 0x8a079c79a81879479289080f78e70d689588607406584503482181) L9 tq GF tM))&&(X (Y 0x8606da5543ce2842031c1180) Mb Bg GF GF))&&(X (Y 0x8e28d088e78d2c81c62052841421c11c0) Mh tL DD tM)))&&((((X (Y Mk) Mj tL DD tM)&&(X (Y 0x8d084e78d5ca5484872851442030c21c11c0) Ml tL DD tM))&&(X (Y 0x8d254b846585283880) LR LR GF DD))&&(X (Y 0x8605543ce2032421c1180) Mv Mv s8 tn)))&&((((X (Y ME) MD AN tn tc)&&(X (Y 0x8a18a089589489285080e7cd54c1c62842031821c1) MF td tn s8))&&(X (Y Jr) tT tL tn tM))&&(X (Y MM) ML td tn s8))))=true:=by decide +kernel
lemma Qd:((((((((((X (Y 0x54f50e4cd48c) MN uQ tn tn)&&(a6 BU tn))&&(a8 tn cZ F5))&&(a6 F5 tn))&&((((X (Y MV) MU tU GF tQ)&&(X (Y M1) M0 AN tn tQ))&&(X (Y EM) EL uC tn tn))&&(X (Y EM) EL uC tc tc)))&&((((X (Y M4) MW MW s8 tn)&&(X (Y Lz) Lq AN s8 tQ))&&(X (Y MV) MU tU DD tn))&&(X (Y EM) EL uC a3 a3)))&&((((X (Y 0x86081f7de89d85b81a7d76d659551355279158f4ce48b68a3895075062851c3182) M6 CL xQ wG)&&(X (Y 0x81e89c81a7d969659451379058e50d64a3484c4482181) Ln wJ a3 a3))&&(X (Y 0x85f7de89c85a7d969659555355279058e54d4ca4883476443431c21c1040) Na wJ a3 a3))&&(a8 xQ b3 BU)))&&(((((((a8 xQ b8 Bl)&&(a8 xQ cV Nd))&&(a6 Nd DD))&&(a8 xQ cW L6))&&((((a6 L6 GF)&&(a8 xQ cX K5))&&(a6 K5 tc))&&(a8 xQ cY HL)))&&((((a6 HL wV)&&(X (Y M4) MW MW wG wV))&&(X (Y EM) EL uC DD tM))&&(X (Y M1) M0 AN a3 a3)))&&((((X (Y DE) Nh s7 a3 a3)&&(X (Y 0x8a189f8958948507ce54d2842031c1) Ni s7 a3 a3))&&(X (Y 0x85f8557937d28507ce78d54a4c8487344343382401380) Nj tL a3 a3))&&(X (Y Mk) Mj tL a3 a3))))&&(((((((X (Y 0x84f80e78d54c3895071c63431c2481040) Hn uQ vn ty)&&(X (Y 0x7da6996588167d579469064f54e58d50c60a3493084043833c2401380) Ns yW vO tn))&&(X (Y MV) MU tU tn vO))&&(X (Y uB) uA tY tn s8))&&((((X (Y 0x85f85e8557928517d04cc78b54a4c94873051c43431c0) Nu AC tn tc)&&(X (Y NF) Nv Nv s8 tn))&&(X (Y 0x5935127ca788887806344302401380) LA LA DD s8))&&(X (Y 0x86055459351289080f3ce7cd78c34a3092484073867c47830c2881800) LE LA DD s8)))&&((((X (Y 0x8a18a081e8978548137924914905cf44e3cd5cc5cb5ca4494c82472c64c54c43430c20c11c0) NJ CZ DD wV)&&(X (Y LW) LV tq GF tc))&&(X (Y 0x8a081681481289080e78d508587406504482181) NK tL GF tM))&&(X (Y 0x8a159585289084e78d58a5484872841030c2401400) NL tL GF tM)))&&((((X (Y vo) vm uQ GF tn)&&(a8 GF b3 vn))&&(a8 GF b8 zG))&&(a8 GF cP L6))))&&(((((((a8 GF cV LH)&&(a8 GF cY Hu))&&(a6 Hu GF))&&(a8 GF cZ NQ))&&((((a6 NQ GF)&&(X (Y NF) Nv Nv wG wV))&&(X (Y ME) MD AN a3 a3))&&(X (Y 0x8608db6da6d88d78558147937516cf68e60d3cb5494c82472463454c31c21c11c0) HW yM GF s8)))&&((((X (Y 0x8e18e08de8dd8db75a6988148d369285180f78e74d6cb6896084875c34422c12c0) tJ yM GF s8)&&(X (Y vE) vD tq s8 tc))&&(X (Y 0x3ce2032421c1180) uQ uQ s8 tn))&&(a8 s8 cY FD)))&&((((a8 s8 cZ zX)&&(X (Y 0x86085d8db6da7588d785581479375255148f68e6cd54c3cb5494c86872463454c36026011c0) Ok Of GF s8))&&(X (Y 0x8e28e18a071a6976d671465361245044f40e2c82c42832021c1180) Op KB GF GF))&&(X (Y MM) ML td a3 a3))))=true:=by decide +kernel
lemma Qe:((((((((((a8 tM b3 uT)&&(a8 tM b8 zN))&&(a8 tM cP zR))&&(a6 zR tM))&&((((a8 tM cX Fz)&&(a8 tM cY zM))&&(a6 zM wV))&&(a8 tM cZ F2)))&&((((a6 F2 tM)&&(X (Y 0x8a089f81e89d79c81b75a6d97d765679571465375270b5ca6095887472c6585483282181) AV Ax zG At))&&(X (Y 0x8e18df8da6d97986577558546537cb7896084875c51432c27412c0) xO Ax vn At))&&(X (Y 0x8e18e085f7de79d81c75b75a6d965078e60d64c30b78a6096463457c46431420c1040) OP tU DD tQ)))&&((((X (Y 0x8a18e089f7de81d81c6d77d659561274f70e6cd60c30b78a2895c85872865434822c1280) OQ vs GF tn)&&(X (Y 0x8e28a18e089f85c79b7986d77d661559274f70e6cd60c30b78a2895c85875434822c1280) OQ vs wG tn))&&(X (Y OT) OR tq Fw ty))&&(X (Y 0x8e089f81e7dc79b7187977d681585274f70e6cd60c30b34a3895c85873c65434822c1280) OQ vs DD tn)))&&(((((((X (Y OT) OR tq DD tc)&&(X (Y LM) LL AC DD tc))&&(X (Y LP) LO uU DD tc))&&(X (Y 0x8e28dd89c7588d088e78d74c70a7086073862852842c2141400) OU uU DD tc))&&((((a8 DD b3 uY)&&(a6 uY DD))&&(a8 DD b8 Bo))&&(a6 Bo DD)))&&((((a8 DD cP Nd)&&(a8 DD cU Hd))&&(a8 DD cW LH))&&(a6 LH GF)))&&((((a8 DD cZ Fw)&&(a6 Fw wG))&&(X (Y 0x81d75c7187548d254b6c8846585283702880) Pe OV GF DD))&&(X (Y vX) vW vS tM tn))))&&(((((((X (Y 0x75c75b6da6976d65d571465345044f40e2c82c42832021c1) Pm v5 tM tM)&&(X (Y 0x7da7988546d36128d184f80e7cd78b6094882c75c34427412c0) Pn Cp a3 a3))&&(X (Y FC) FB wJ a3 a3))&&(h7 tC 10 14 tj))&&((((h7 tJ 10 14 tK)&&(a6 Po uO))&&(a6 Po xQ))&&(h7 zD 10 14 zW)))&&((((h7 Ax 10 14 At)&&(h7 Bv 12 14 Pt))&&(a6 Pt tn))&&(h7 DK 10 14 Du)))&&((((h7 DL 10 14 DM)&&(h7 DT 10 14 DO))&&(h7 wq 10 14 yQ))&&(h7 DT 10 14 DP))))&&(((((((h7 DT 10 14 Ck)&&(h7 DK 10 14 Fw))&&(h7 FI 10 14 Fy))&&(h7 FR 11 14 FT))&&((((h7 wq 10 14 F2)&&(h7 Ax 10 14 zX))&&(h7 FI 10 14 F5))&&(h7 Ht 12 14 wG)))&&((((h7 HF 10 14 HG)&&(h7 Ax 10 14 HB))&&(h7 HK 10 14 HL))&&(h7 HR 11 14 zM)))&&((((h7 HS 11 14 FD)&&(h7 HW 10 14 tr))&&(h7 AV 10 14 K1))&&(h7 wq 10 14 DN))))=true:=by decide +kernel
lemma Qf:(((((((h7 xO 10 14 K5)&&(h7 Li 11 14 Fz))&&(h7 AT 10 14 te))&&(h7 IM 10 14 ty))&&((((h7 LR 10 14 LH)&&(h7 LZ 11 14 He))&&(h7 HK 10 14 L6))&&(a6 PB GF)))&&((((a6 PB tM)&&(h7 AV 10 14 zG))&&(h7 xO 10 14 vn))&&(h7 Pe 11 14 GF)))&&((((h7 Pf 12 14 DD)&&(h7 Pi 12 14 vO))&&(h7 Bg 11 14 s8))&&(h7 Bv 12 14 tn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qg:(((((((a5 s7 s9 ta tb 0 0 6 [] di s8)&&(a5 td s9 tf tg 16 17 8 [] th te))&&(a5 tm 8456 49798 tp 0 0 5 [] di tn))&&(a5 tq 9496 ts tg 16 18 8 [] tu tr))&&((((a5 tx 8488 tz tA 16 18 8 [] tu ty)&&(a5 tC tD tE tF tH tI 10 [] tG tj))&&(a5 tL 9488 82054 tb 0 0 6 [] di tM))&&(a5 tq 9496 ts tg 528 561 8 [] tO tc)))&&((((a5 tU tV tW tF 16912 19024 9 [] tX tQ)&&(a5 tY tZ t4 t6 16 16 7 [] t7 tc))&&(a5 uC uD uE uF 16912 17968 9 [] uG tc))&&(a5 uI uJ uK uL 528 528 10 [] uM tQ)))&&((((a5 uQ 8456 53959 uS 16 18 8 [] tu uR)&&(a5 tL 9488 82054 tb 0 0 5 [] di a3))&&(a5 uU 9488 86215 tA 16 18 8 [] uW uV))&&(a5 uQ 8456 53959 uS 16 18 8 [] tu ty)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qh:(((((((a5 uQ 8456 53959 uS 16 16 6 [] tu tn)&&(a5 vs vt vu vv 16 16 9 [] vw uR))&&(a5 vs vt vu vv 16 16 9 [b8] vw uT))&&(a5 vs vt vu vv 16 16 9 [b9,b8] vx uY))&&((((a5 vs vt vu vv 16 16 9 [cV,b9,b8] vy vn)&&(a5 vs vt vu vv tH vA 9 [cW,cV,b9,b8] vz tn))&&(a5 tq 9496 ts tg 16 16 6 [] uW a3))&&(a5 vG vH vI vJ vL vM 10 [] vK uO)))&&((((a5 vS vT vU tg 528 561 8 [] vV vO)&&(a5 td s9 tf tg 16 16 7 [] th s8))&&(a5 v5 v6 v7 wc 16912 17968 9 [] wd tn))&&(a5 wj 1304 wk tb 0 0 5 [] di tn)))&&((((a5 s7 s9 ta tb 0 0 5 [] di a3)&&(a5 wm wn wo tp 0 0 5 [] di a3))&&(a5 wq wr wt wc wv ww 9 [] wu tn))&&(a5 wq wr wt wc 16 16 9 [] wx tc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qi:(((((((a5 wA wB wC t6 16 18 8 [] wD uR)&&(a5 tq 9496 ts tg 16 18 8 [] tu wH))&&(a5 tq 9496 ts tg 16 18 8 [] uW wI))&&(a5 wJ wK wL t6 16 17 8 [] wM tr))&&((((a5 wJ wK wL t6 vL wQ 7 [] wP a3)&&(a5 wR wn wS t6 16 16 6 [] wT a3))&&(a5 wq wr wt wc 16 16 9 [] wW wF))&&(a5 wq wr wt wc 16 16 9 [cX] wx wH)))&&((((a5 wq wr wt wc 16 16 9 [cZ,cX] wx wI)&&(a5 wq wr wt wc 16 16 9 [dg,cZ,cX] wX tr))&&(a5 wq wr wt wc vL wZ 9 [b3,dg,cZ,cX] wY wV))&&(a5 tq 9496 ts tg 528 561 8 [] tO tM)))&&((((a5 wq wr wt wc 16 16 9 [] wx tM)&&(a5 xB xC xD tb 0 0 5 [] di tQ))&&(a5 vS vT vU tg vL xF 8 [] xE tQ))&&(a5 wq wr wt wc 16 16 9 [] xI vO)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qj:(((((((a5 wq wr wt wc 16 16 9 [] xI tQ)&&(a5 wq wr wt wc xM xN 9 [dg,cU,cZ,b9,cY,b8,cX,b3] xL a3))&&(a5 tY tZ t4 t6 16 16 6 [] xR a3))&&(a5 xV xW xX tg 16 16 6 [] xY a3))&&((((a5 yB yC yD uF tH yF 8 [] yE a3)&&(a5 td s9 tf tg 16 16 6 [] xR a3))&&(a5 yM yN yO tF vL xF 8 [] yP a3))&&(a5 tq 9496 ts tg 528 561 8 [] tO yQ)))&&((((a5 tY tZ t4 t6 16 17 8 [] t7 yQ)&&(a5 yW yX yY tg 16 17 7 [] yZ yQ))&&(a5 y4 y5 zA uF vL zC 10 [] zB tK))&&(a5 tx 8488 tz tA 16 18 8 [] tu te)))&&((((a5 wA wB wC t6 16 18 8 [] wD ty)&&(a5 td s9 tf tg 16 16 7 [] th zG))&&(a5 zI zJ zK uF vL zC 10 [] zL tj))&&(a5 tx 8488 tz tA 16 18 8 [] tu uR)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qk:(((((a5 tx 8488 tz tA 16 18 8 [] tu zN)&&(a5 tx 8488 tz tA 16 18 8 [] tu zO))&&(((a5 td s9 tf tg 16 18 8 [] xR zR)&&(a5 tq 9496 ts tg 16 17 8 [] t7 zM))&&(a5 tx 8488 tz tA 16 17 7 [] tu zX)))&&(((a5 zD Ak Al uF 16 17 10 [cY,cU] Am Aj)&&(a5 zD Ak Al uF 16 17 10 [b3,cY,cU] Am An))&&(a5 zD Ak Al uF 16 17 10 [b8,b3,cY,cU] Am Ao)))&&(((a5 zD Ak Al uF 16 17 10 [cX,b8,b3,cY,cU] Aq Ap)&&(a5 zD Ak Al uF 16912 20049 10 [cZ,cX,b8,b3,cY,cU] Ar zW))&&(a5 wR wn wS t6 16 18 8 [] wT zG)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ql:(((((((a5 Ax Ay Az wc tH AB 10 [] AA At)&&(a5 AC 9272 AD tg 16 16 7 [] AE tc))&&(a5 AF AG AH t6 16 16 7 [] AI tc))&&(a5 AJ AK AL tg 16 16 7 [] AM tc))&&((((a5 AN AO AP uF tH tI 9 [] AQ tc)&&(a5 AX AY AZ A6 16 16 9 [] A7 s8))&&(a5 tY tZ t4 t6 16 16 7 [] t7 tM))&&(a5 Bg Bh Bi Bj 16 17 11 [] Bk zN)))&&((((a5 Bg Bh Bi Bj 16 17 11 [b9] Bk Bl)&&(a5 Bg Bh Bi Bj 16 17 11 [cP,b9] Bn Bm))&&(a5 Bg Bh Bi Bj 16 17 11 [cU,cP,b9] Bk Bo))&&(a5 Bg Bh Bi Bj 16912 18993 11 [cV,cU,cP,b9] Bp zG)))&&((((a5 Bg Bh Bi Bj vL xF 11 [cW,cV,cU,cP,b9] Bq te)&&(a5 Bg Bh Bi Bj Bs Bt 11 [cX,cW,cV,cU,cP,b9] Br s8))&&(a5 Bv Bw Bx By 16 16 12 [] Bz tn))&&(a5 xV xW xX tg 16 16 7 [] AM tc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qm:(((((((a5 xB xC xD tb 0 0 5 [] di s8)&&(a5 BE BF BG uF BJ BK 9 [] BH s8))&&(a5 BE BF BG uF 16 16 9 [] BL xQ))&&(a5 BO vT BP uF 528 560 9 [] BQ vO))&&((((a5 xV xW xX tg 16 17 8 [] AM zP)&&(a5 xV xW xX tg 16 18 8 [] BT BS))&&(a5 wJ wK wL t6 16 17 8 [] BW BV))&&(a5 vS vT vU tg 16 17 7 [] BZ tn)))&&((((a5 BE BF BG uF 16 16 9 [] B8 uR)&&(a5 BE BF BG uF 16 16 9 [b8] B8 BU))&&(a5 BE BF BG uF 16 16 9 [cP,b8] B9 BV))&&(a5 BE BF BG uF 16 16 9 [cU,cP,b8] B9 ty)))&&((((a5 BE BF BG uF vL Cb 9 [cX,cU,cP,b8] Ca tn)&&(a5 BO vT BP uF 16 16 9 [] Cc tQ))&&(a5 Cg BF Ch Bj 16 16 10 [] Ci uR))&&(a5 Cg BF Ch Bj 16 16 10 [b8] Ci BU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qn:(((((((a5 Cg BF Ch Bj 16 16 10 [cP,b8] Cj BV)&&(a5 Cg BF Ch Bj 16 16 10 [cU,cP,b8] Ci ty))&&(a5 Cg BF Ch Bj 16 16 10 [cX,cU,cP,b8] Ci tr))&&(a5 Cg BF Ch Bj 16 16 10 [cY,cX,cU,cP,b8] Cj Ck))&&((((a5 Cg BF Ch Bj tH Cm 10 [dg,cY,cX,cU,cP,b8] Cl tn)&&(a5 Cp Cq Cr Bj 16 16 10 [] Cs tn))&&(a5 yM yN yO tF 16 16 9 [] Cu s8))&&(a5 Cp Cq Cr Bj 16 16 10 [] Cv s8)))&&((((a5 Cp Cq Cr Bj 16 16 10 [] Cw xQ)&&(a5 v5 v6 v7 wc 16 16 9 [] Cy vO))&&(a5 Cp Cq Cr Bj 16 16 10 [] Cs vO))&&(a5 tq 9496 ts tg 16 18 8 [] tu uR)))&&((((a5 tq 9496 ts tg 16 17 8 [] t7 uT)&&(a5 uC uD uE uF 16 16 9 [] wx uR))&&(a5 uC uD uE uF 16 16 9 [b8] wx uT))&&(a5 uC uD uE uF 16 16 9 [b9,b8] CC BU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qo:(((((((a5 uC uD uE uF 16 16 9 [cP,b9,b8] CD ty)&&(a5 uC uD uE uF wv CF 9 [cX,cP,b9,b8] CE tn))&&(a5 Cp Cq Cr Bj 528 528 10 [] CH tc))&&(a5 Cp Cq Cr Bj 528 528 10 [] CI wV))&&((((a5 uC uD uE uF 528 561 8 [] CJ a3)&&(a5 CL CM CN CO 16 16 8 [] CP wG))&&(a5 Cp Cq Cr Bj Bs CS 10 [] CR wG))&&(a5 uC uD uE uF 16 16 9 [] wx tM)))&&((((a5 Cp Cq Cr Bj 528 528 10 [] CT uO)&&(a5 Cp Cq Cr Bj tH CX 10 [dh,cZ,cY,cX,cU,cP,b8,b3] CW a3))&&(a5 CZ C0 C1 vv 16 16 9 [] C2 wV))&&(a5 C4 C5 C6 vJ 16 16 10 [] C7 uO)))&&((((a5 C8 Da Db uL 16 16 10 [] Dc tn)&&(a5 De Df Dh tF 16 17 8 [] Di tn))&&(a5 Dk Dl Dm CO 528 528 8 [] Dn s8))&&(a5 Dp wr Dq uL 16912 17968 10 [] Dr tn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qp:(((((((a5 tq 9496 ts tg 528 561 8 [] tO ty)&&(a5 DF DG DH uF vL DJ 10 [] DI Du))&&(a5 vS vT vU tg 16 17 8 [] BW DN))&&(a5 vS vT vU tg 16 17 8 [] BW DP))&&((((a5 wA wB wC t6 16 18 8 [] DQ Ck)&&(a5 DT DU DV uF vL wQ 10 [] DW DO))&&(a5 AC 9272 AD tg 16 17 8 [] AE DY))&&(a5 AC 9272 AD tg 16 18 8 [] EA DZ)))&&((((a5 wJ wK wL t6 528 561 8 [] EB Ck)&&(a5 AJ AK AL tg 16 16 6 [] xY a3))&&(a5 AN AO AP uF 16 16 9 [] ED DY))&&(a5 AN AO AP uF 16 16 9 [cX] ED DZ)))&&((((a5 AN AO AP uF 16 16 9 [cZ,cX] ED BS)&&(a5 AN AO AP uF 16 16 9 [dh,cZ,cX] EE DP))&&(a5 AN AO AP uF tH EG 9 [b8,dh,cZ,cX] EF tQ))&&(a5 tY tZ t4 t6 16 17 8 [] t7 DY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qq:(((((((a5 tq 9496 ts tg 16 17 7 [] uW tQ)&&(a5 uC uD uE uF 16 16 9 [] EI DY))&&(a5 uC uD uE uF 16 16 9 [cX] wx wI))&&(a5 uC uD uE uF 16 16 9 [cY,cX] wx DZ))&&((((a5 uC uD uE uF 16 16 9 [cZ,cY,cX] EJ Ck)&&(a5 uC uD uE uF tH AB 9 [b3,cZ,cY,cX] EK tQ))&&(a5 wR wn wS t6 16 18 8 [] wT Bl))&&(a5 tq 9496 ts tg 16 17 8 [] t7 wF)))&&((((a5 ES ET EU uF 16 16 9 [] EV uR)&&(a5 ES ET EU uF 16 16 9 [b8] EV BV))&&(a5 ES ET EU uF 16 16 9 [cU,b8] EW uY))&&(a5 ES ET EU uF 16 16 9 [cV,cU,b8] EX vn)))&&((((a5 ES ET EU uF vL wZ 9 [cW,cV,cU,b8] EY tn)&&(a5 wJ wK wL t6 528 561 8 [] EZ te))&&(a5 DF DG DH uF tH tI 10 [] E9 DM))&&(a5 xV xW xX tg 16 17 8 [] AM Fz)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qr:(((((((a5 wJ wK wL t6 16 17 8 [] FE FD)&&(a5 vS vT vU tg 16 18 8 [] FG FD))&&(a5 FI FJ FK uF tH tI 10 [] FL Fy))&&(a5 Dd FO FP uL vL Cb 11 [] FQ tK))&&((((a5 FY FZ F0 wc vL wQ 10 [] F1 Fw)&&(a5 FI FJ FK uF 16912 17969 10 [] F4 DP))&&(a5 wA wB wC t6 16 18 8 [] FG DY))&&(a5 DT DU DV uF 16 16 9 [] EJ uR)))&&((((a5 DT DU DV uF 16 16 9 [b8] EJ BU)&&(a5 DT DU DV uF 16 16 9 [cP,b8] Ga BV))&&(a5 DT DU DV uF 16 16 9 [cU,cP,b8] EJ ty))&&(a5 DT DU DV uF xM Gc 9 [cX,cU,cP,b8] Gb tn)))&&((((a5 DT DU DV uF 528 528 9 [] Gf vO)&&(a5 DT DU DV uF wv Gh 9 [dg,cU,cZ,cP,cY,b8,cX,b3] Gg a3))&&(a5 Gi DU Gj Bj 16 16 10 [] Gk tc))&&(a5 wJ wK wL t6 16 17 8 [] BW Bm)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qs:(((((((a5 wJ wK wL t6 16 17 8 [] wM uR)&&(a5 Gn C5 Go uF 16 16 9 [] wX BV))&&(a5 Gn C5 Go uF 16 16 9 [b3] wX Bm))&&(a5 Gn C5 Go uF 16 16 9 [b8,b3] wX Gl))&&((((a5 Gn C5 Go uF 16 16 9 [b9,b8,b3] Gp DN)&&(a5 Gn C5 Go uF 16912 19025 9 [cX,b9,b8,b3] Gq vO))&&(a5 Gn C5 Go uF 16 16 9 [] Gv tM))&&(a5 Gn C5 Go uF wv CF 9 [] Gy s8)))&&((((a5 Gn C5 Go uF vL GB 9 [] GA tn)&&(a5 GI GJ GK A6 16 16 9 [] GM tn))&&(a5 GI GJ GK A6 16912 19025 9 [] GT xQ))&&(a5 GU GV GW A6 16 16 9 [] GX vO)))&&((((a5 G1 G2 Ha Bj 16 17 11 [] Hb BV)&&(a5 G1 G2 Ha Bj 16 17 11 [b3] Hc Bm))&&(a5 G1 G2 Ha Bj 16 17 11 [b8,b3] Hb Hd))&&(a5 G1 G2 Ha Bj tH tI 11 [cV,b8,b3] Hf He)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qt:(((((a5 G1 G2 Ha Bj BJ Hh 11 [cW,cV,b8,b3] Hg DN)&&(a5 G1 G2 Ha Bj BJ Hh 11 [cX,cW,cV,b8,b3] Hi DM))&&((a5 G1 G2 Ha Bj wv Hk 11 [dg,cX,cW,cV,b8,b3] Hj vO)&&(a5 vS vT vU tg 16 16 6 [] BZ a3)))&&((a5 Ho Hp Hq uL BJ Hs 10 [] Hr wV)&&(a5 Ht Hv Hw Hx 16 17 12 [] Hy Hu)))&&(((a5 Ht Hv Hw Hx 16 17 12 [cW] Hy wF)&&(a5 Ht Hv Hw Hx 16 17 12 [cX,cW] Hy wH))&&(a5 Ht Hv Hw Hx 16 17 12 [cZ,cX,cW] Hy wI)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qu:(((((((a5 Ht Hv Hw Hx tH HA 12 [dg,cZ,cX,cW] Hz FD)&&(a5 Ht Hv Hw Hx 16 16 12 [b8,dg,cZ,cX,cW] HC HB))&&(a5 Ht Hv Hw Hx wv HE 12 [cU,b8,dg,cZ,cX,cW] HD wV))&&(a5 vS vT vU tg 528 561 8 [] vV Ck))&&((((a5 Ax Ay Az wc vL DJ 10 [] HJ HB)&&(a5 HM HN HO HP 16 16 11 [] HQ Fw))&&(a5 HS HT HU Bj 16 16 11 [] HV FD))&&(a5 HX HY HZ uL 16 16 10 [] Hb tn)))&&((((a5 uU 9488 86215 tA 16 16 6 [] uW s8)&&(a5 C4 C5 C6 vJ tH Ic 10 [] Ib tn))&&(a5 tU tV tW tF 16 16 9 [] Id tn))&&(a5 uU 9488 86215 tA 16 18 8 [] uW uR)))&&((((a5 uU 9488 86215 tA 16 17 8 [] t7 zN)&&(a5 uU 9488 86215 tA 16 17 8 [] t7 DY))&&(a5 Il Im In tF 16 16 9 [] Io uR))&&(a5 Il Im In tF 16 16 9 [b3] Io zN)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qv:(((((((a5 Il Im In tF 16 16 9 [b9,b3] vx Bo)&&(a5 Il Im In tF 16912 19026 9 [cV,b9,b3] Ip zG))&&(a5 Il Im In tF wv Ir 9 [cW,cV,b9,b3] Iq s8))&&(a5 vG vH vI vJ 16 16 10 [] Iu s8))&&((((a5 Ix Iy Iz vJ 16 16 10 [] IA tn)&&(a5 IB IC ID uL 16 16 10 [] IE tn))&&(a5 IG IH II vJ 528 528 10 [] IJ tn))&&(a5 td s9 tf tg 16 16 7 [] th tc)))&&((((a5 IQ IS IT vv 16 16 8 [] IU tn)&&(a5 IX IY IZ tF 16 16 8 [] I9 tn))&&(a5 Jb Jc Jd Je 16 17 12 [] Jf uR))&&(a5 Jb Jc Jd Je 16 17 12 [b8] Jf uT)))&&((((a5 Jb Jc Jd Je 16 17 12 [b9,b8] Jf BV)&&(a5 Jb Jc Jd Je 16 17 12 [cU,b9,b8] Jf uY))&&(a5 Jb Jc Jd Je tH Jh 12 [cV,cU,b9,b8] Jg vn))&&(a5 Jb Jc Jd Je wv Jj 12 [cW,cV,cU,b9,b8] Ji ty)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qw:(((((a5 Jb Jc Jd Je xM Jl 12 [cX,cW,cV,cU,b9,b8] Jk tn)&&(a5 HX HY HZ uL 16 16 10 [] Bn s8))&&(((a5 vG vH vI vJ 16 16 10 [] Jm tn)&&(a5 Jb Jc Jd Je 528 528 11 [] Jn s8))&&(a5 HX HY HZ uL 16 16 10 [] Hb vO)))&&(((a5 IB IC ID uL 16 16 10 [] IE vO)&&(a5 Jb Jc Jd Je 528 528 11 [] Jo vO))&&(a5 HX HY HZ uL 16 16 10 [] Hb DD)))&&(((a5 Ix Iy Iz vJ 16 16 10 [] IA DD)&&(a5 Jb Jc Jd Je 528 528 11 [] Jp DD))&&(a5 AN AO AP uF vL GB 8 [] Jq a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qx:(((((((a5 HX HY HZ uL vL Jt 10 [] Js GF)&&(a5 Jb Jc Jd Je 16 16 11 [] Jf GF))&&(a5 HX HY HZ uL 528 528 10 [] Ju tc))&&(a5 Jb Jc Jd Je 16 16 11 [] Jf tc))&&((((a5 C4 C5 C6 vJ 16 16 10 [] IE wV)&&(a5 IG IH II vJ 16 16 10 [] Dc wV))&&(a5 Jb Jc Jd Je 528 528 11 [] Jv wV))&&(a5 HX HY HZ uL 528 528 10 [] Jw tQ)))&&((((a5 Jb Jc Jd Je 16 16 11 [] Jf tQ)&&(a5 vG vH vI vJ 528 528 10 [] Jx wV))&&(a5 Jb Jc Jd Je 16 16 11 [] Jy uO))&&(a5 Jz JA JB uL 16 16 10 [] Hb GF)))&&((((a5 Jz JA JB uL 528 528 10 [] JD tn)&&(a5 Jz JA JB uL 16 16 10 [] JE tc))&&(a5 Jz JA JB uL 528 528 10 [] JF s8))&&(a5 Jz JA JB uL 16 16 10 [] Hb wV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qy:((((((a5 Jz JA JB uL Bs JK 10 [dh,cV,dg,cU,cY,b8,cX,b3,cW] JJ a3)&&(a5 Il Im In tF 16 16 7 [] JM a3))&&(a5 tU tV tW tF 16 16 7 [] JN a3))&&((((a5 Jb Jc Jd Je tH Cm 11 [dh,dg,cY,cX,cW,cV,cU,b8,b3] JO a3)&&(a5 JS Ak JT vJ BJ JV 10 [] JU tn))&&(a5 tY tZ t4 t6 528 561 8 [] J0 te))&&(a5 uU 9488 86215 tA 16 16 7 [] t7 tc)))&&((((a5 J3 wK J4 tF 16 16 8 [] J5 tc)&&(a5 J7 J8 J9 uF 16 16 8 [] Ka tn))&&(a5 Kc Kd Ke Je 16 17 12 [] Kf uR))&&(a5 Kc Kd Ke Je 16 17 12 [b8] Kf uT)))&&((((a5 Kc Kd Ke Je 16 17 12 [b9,b8] Kf BV)&&(a5 Kc Kd Ke Je 16 17 12 [cU,b9,b8] Kf uY))&&(a5 Kc Kd Ke Je tH Kh 12 [cV,cU,b9,b8] Kg vn))&&(a5 Kc Kd Ke Je tH EG 12 [cW,cV,cU,b9,b8] Ki ty)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qz:(((((((a5 Kc Kd Ke Je Kk Kl 12 [cX,cW,cV,cU,b9,b8] Kj tn)&&(a5 Km Kn Ko uL 16 16 10 [] Kp tn))&&(a5 Ku Kv Kw uF 16 16 8 [] Kx s8))&&(a5 uU 9488 86215 tA 16 16 6 [] uW wV))&&((((a5 KB KC KD uL vL KF 10 [] KE GF)&&(a5 Kc Kd Ke Je 528 528 11 [] KH GF))&&(a5 Kc Kd Ke Je 528 528 11 [] KJ s8))&&(a5 JS Ak JT vJ 16 16 10 [] KK tc)))&&((((a5 Km Kn Ko uL 16 16 10 [] KL xQ)&&(a5 Kc Kd Ke Je 528 528 11 [] KM tc))&&(a5 C8 Da Db uL 16 16 10 [] KN vO))&&(a5 KO KP KQ uL 16 16 10 [] KK vO)))&&((((a5 Kc Kd Ke Je 528 528 11 [] KR vO)&&(a5 C8 Da Db uL 528 528 10 [] KS wV))&&(a5 Kc Kd Ke Je 16 16 11 [] Kf wV))&&(a5 C8 Da Db uL 16 16 10 [] KN DD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QA:((((a5 KT AO KU vJ 16 16 10 [] KV tQ)&&(a5 Kc Kd Ke Je 528 528 11 [] KX DD))&&(a5 Kc Kd Ke Je 16 16 11 [] Kf wG))&&((a5 Kc Kd Ke Je 16 16 11 [] Jy uO)&&(a5 vs vt vu vv 16 17 7 [] KY a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QB:(a5 Kc Kd Ke Je Kk K0 11 [dh,cZ,cV,cY,cU,cX,b8,cW,b3] KZ a3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QC:(((((((a5 wR wn wS t6 16 18 8 [] K3 FD)&&(a5 Ax Ay Az wc vL wQ 10 [] K4 Fy))&&(a5 tY tZ t4 t6 528 561 8 [] J0 Fz))&&(a5 AC 9272 AD tg 528 561 8 [] K8 Fz))&&((((a5 Lc Ld Lf wc vL zC 10 [] Lg K1)&&(a5 Li Lj Lk uL 16 16 11 [] Ll Fz))&&(a5 AF AG AH t6 16 17 8 [] AI ty))&&(a5 Lq Lr Ls uF vL wQ 10 [] Lu Du)))&&((((a5 IG IH II vJ 16 16 10 [] Lv tc)&&(a5 Lw tZ Lx tF 16 16 8 [] Ly tc))&&(a5 LA LB LC uL vL GB 10 [] LD tc))&&(a5 LG LI LJ t6 16 17 8 [] LK LH)))&&((((a5 uU 9488 86215 tA 16 17 8 [] t7 Fz)&&(a5 LR LS LT uF tH tI 10 [] LU LH))&&(a5 ES ET EU uF vL wQ 10 [] LX Du))&&(a5 Ho Hp Hq uL 16 16 11 [] LY Fw)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QD:((((a5 tJ L3 L4 tF vL wQ 10 [] L5 tj)&&((a5 Bg Bh Bi Bj vL KF 10 [] Ma GF)&&(a5 Mc Md Me Mf 16 16 11 [] Mg GF)))&&(a5 LG LI LJ t6 16 16 7 [] Mi DD))&&((a5 LR LS LT uF 16912 19025 9 [] Mm DD)&&(a5 Mn Mo Mp Bj 16 16 10 [] Mq GF)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QE:(a5 Mr Ms Mt Mf 16 16 11 [] Mu GF)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QF:(((((((a5 Mv Mw Mx My 16 16 10 [] Dc tn)&&(a5 Mz MA MB uL 16 16 10 [] MC tn))&&(a5 MG MH MI vJ tH MK 10 [] MJ tn))&&(a5 MO 1304 MP tA 16 16 6 [] MQ tn))&&((((a5 MR uD MS vJ 16 16 10 [] MC uR)&&(a5 MR uD MS vJ 16 16 10 [b8] MC uT))&&(a5 MR uD MS vJ 16 16 10 [b9,b8] MC BU))&&(a5 MR uD MS vJ 16 16 10 [cP,b9,b8] MC ty)))&&((((a5 MR uD MS vJ 16 16 10 [cX,cP,b9,b8] MC tr)&&(a5 MR uD MS vJ 16 16 10 [cY,cX,cP,b9,b8] MC F5))&&(a5 MR uD MS vJ tH Cm 10 [cZ,cY,cX,cP,b9,b8] MT tn))&&(a5 MW MX MY uL 16 16 10 [] MZ GF)))&&((((a5 MW MX MY uL 528 528 10 [] M2 tn)&&(a5 MW MX MY uL 16 16 10 [] M3 tc))&&(a5 MW MX MY uL 16 16 10 [] M5 wV))&&(a5 MW MX MY uL 16 16 10 [] Nb BU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QG:(((((((a5 MW MX MY uL 16 16 10 [b3] Nc Bl)&&(a5 MW MX MY uL 16 16 10 [b8,b3] MZ Nd))&&(a5 MW MX MY uL 16 16 10 [cV,b8,b3] MZ L6))&&(a5 MW MX MY uL 16 16 10 [cW,cV,b8,b3] M3 K5))&&((((a5 MW MX MY uL 16 16 10 [cX,cW,cV,b8,b3] M5 HL)&&(a5 MW MX MY uL vL xF 10 [cY,cX,cW,cV,b8,b3] Nf xQ))&&(a5 MW MX MY uL 528 528 10 [] Ng DD))&&(a5 MW MX MY uL 16 16 10 [] M3 tQ)))&&((((a5 MW MX MY uL Nl Nm 10 [dg,cV,cZ,cP,cY,b8,cX,b3,cW] Nk a3)&&(a5 LA LB LC uL 528 528 9 [] Nn a3))&&(a5 No Np Nq tF 16 16 8 [] Nr tn))&&(a5 yW yX yY tg 16 16 6 [] yZ tn)))&&((((a5 tU tV tW tF 16 17 8 [] Nt vO)&&(a5 tY tZ t4 t6 16 16 7 [] th s8))&&(a5 Nv Nw Nx Je 16 17 12 [] Ny uR))&&(a5 Nv Nw Nx Je 16 17 12 [b8] Ny uT)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QH:((((a5 Nv Nw Nx Je 16 17 12 [b9,b8] Ny BU)&&(a5 Nv Nw Nx Je 16 17 12 [cP,b9,b8] Ny uY))&&(a5 Nv Nw Nx Je Bs NA 12 [cV,cP,b9,b8] Nz ty))&&(a5 Nv Nw Nx Je BJ NC 12 [cX,cV,cP,b9,b8] NB vn))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QI:(a5 Nv Nw Nx Je Nl NE 12 [cW,cX,cV,cP,b9,b8] ND tn)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QJ:(((((((a5 Nv Nw Nx Je 16 16 11 [] NH xQ)&&(a5 LA LB LC uL 16 16 10 [] Bk s8))&&(a5 Nv Nw Nx Je 528 528 11 [] NI DD))&&(a5 NM NN NO My 16 16 10 [] MZ vn))&&((((a5 NM NN NO My 16 16 10 [b3] MZ zG)&&(a5 NM NN NO My 16 16 10 [b8,b3] MZ L6))&&(a5 NM NN NO My 16 16 10 [cP,b8,b3] NP LH))&&(a5 NM NN NO My 16 16 10 [cV,cP,b8,b3] MZ Hu)))&&((((a5 NM NN NO My 16 16 10 [cY,cV,cP,b8,b3] MZ NQ)&&(a5 NM NN NO My tH AB 10 [cZ,cY,cV,cP,b8,b3] NR GF))&&(a5 Nv Nw Nx Je 16 16 11 [] NS GF))&&(a5 MR uD MS vJ 16 16 10 [] MC tc)))&&((((a5 Nv Nw Nx Je 528 528 11 [] NT tc)&&(a5 Nv Nw Nx Je 528 528 11 [] NU wV))&&(a5 NV NW NX tF 16 16 7 [] NY a3))&&(a5 Nv Nw Nx Je wv Oa 11 [cZ,cY,cX,cW,cV,cP,b8,b3] NZ a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QK:(((((((a5 Ob Oc Od vJ 528 528 10 [] Oe GF)&&(a5 Of yN Og My 16 16 10 [] Cv uR))&&(a5 Of yN Og My 16 16 10 [b3] Cv zN))&&(a5 Of yN Og My 16 16 10 [b9,b3] Cv Bl))&&((((a5 Of yN Og My 16 16 10 [cP,b9,b3] Cv te)&&(a5 Of yN Og My 16 16 10 [cX,cP,b9,b3] Oh FD))&&(a5 Of yN Og My 16 16 10 [cY,cX,cP,b9,b3] Cv zX))&&(a5 Of yN Og My tH Oj 10 [cZ,cY,cX,cP,b9,b3] Oi s8)))&&((((a5 Ol Oc Om On 528 528 11 [] Oo GF)&&(a5 Oq Os Ot Ou 16 16 11 [] Ov GF))&&(a5 Ow Ox Oy wc 16 16 9 [] Gv tM))&&(a5 Oz OA OB Bj 528 528 10 [] OC tM)))&&((((a5 Ow Ox Oy wc vL GB 9 [] OD s8)&&(a5 Oz OA OB Bj 528 528 10 [] OE s8))&&(a5 Of yN Og My 16 16 10 [] Oh wV))&&(a5 xV xW xX tg 16 16 7 [] AM tM)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QL:((((((a5 OF xW OG uF 16 16 8 [] OH tM)&&(a5 OI OA OJ By 16 16 11 [] OK uT))&&(a5 OI OA OJ By 16 16 11 [b3] OK zN))&&((((a5 OI OA OJ By 16 16 11 [b8,b3] OK zR)&&(a5 OI OA OJ By 16 16 11 [cP,b8,b3] OL Fz))&&(a5 OI OA OJ By 16 16 11 [cX,cP,b8,b3] OM zM))&&(a5 OI OA OJ By 16 16 11 [cY,cX,cP,b8,b3] OK F2)))&&(((a5 OI OA OJ By tH OO 11 [cZ,cY,cX,cP,b8,b3] ON tM)&&(a5 OV OW OX uL 16 17 11 [] OY uY))&&(a5 OV OW OX uL 16 17 11 [b3] OY Bo)))&&((((a5 OV OW OX uL 16 17 11 [b8,b3] Mq Nd)&&(a5 OV OW OX uL 16 17 11 [cP,b8,b3] OY Hd))&&(a5 OV OW OX uL BJ Pa 11 [cU,cP,b8,b3] OZ LH))&&(a5 OV OW OX uL vL zC 11 [cW,cU,cP,b8,b3] Pb Fw)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QM:((((a5 OV OW OX uL Bs Pd 11 [cZ,cW,cU,cP,b8,b3] Pc DD)&&(a5 Pf OW Pg Ou 16 16 12 [] Ph DD))&&(a5 Pi Pj Pk Mf 16 16 12 [] HC vO))&&(a5 v5 v6 v7 wc 16 16 8 [] Pl tM))=true:=by decide +kernel
lemma dj:V s7 s8 6:=d7 (a9 (G (G (G PM))) (G (G (G PO)))) a4 (G (G Qg))
lemma dk:V s7 tc 6:=Z (G (G (G PV))) dj
lemma dl:V td te 8:=d7 (a9 (H (G (G PM))) (H (G (G PO)))) (I (b5 (H (G (G PV))) dk) a4) (H (G Qg))
lemma dm:V ti tj 8:=Z (F (G (G PV))) dl
lemma dn:V tk tj 8:=Z (E (G (G PV))) dl
lemma dp:V tm tn 5:=d7 (a9 (F (G (G PM))) (F (G (G PO)))) a4 (F (G Qg))
lemma dq:V tq tr 8:=d7 (a9 (E (G (G PM))) (E (G (G PO)))) (I (b5 (G (H (G PV))) dp) a4) (E (G Qg))
lemma dr:V tv tj 8:=Z (H (H (G PV))) dq
lemma ds:V tw tj 8:=Z (F (H (G PV))) dq
lemma dt:V tx ty 8:=d7 (a9 (G (H (G PM))) (G (H (G PO)))) (I (b5 (E (H (G PV))) dp) a4) (G (H Qg))
lemma du:V tB tj 8:=Z (G (F (G PV))) dt
lemma dv:V tC tj 10:=d7 (a9 (H (H (G PM))) (H (H (G PO)))) (I dm (I dn (I dr (I ds (I du a4))))) (H (H Qg))
lemma dw:V tJ tK 10:=Z (H (F (G PV))) dv
lemma dx:V tL tM 6:=d7 (a9 (F (H (G PM))) (F (H (G PO)))) a4 (F (H Qg))
lemma dy:V tL tc 6:=Z (F (F (G PV))) dx
lemma dz:V tN tc 6:=Z (E (F (G PV))) dx
lemma dB:V tq tc 8:=d7 (a9 (E (G (G PM))) (E (H (G PO)))) (I dy (I dz a4)) (E (H Qg))
lemma dC:V tP tQ 8:=Z (G (E (G PV))) dB
lemma dD:V tS tQ 6:=Z (H (E (G PV))) dx
lemma dE:V tT tQ 6:=Z (F (E (G PV))) dx
lemma dF:V tU tQ 9:=d7 (a9 (E (H (G PM))) (G (F (G PO)))) (I dC (I dD (I dE a4))) (G (F Qg))
lemma dG:V tY tc 7:=d7 (a9 (G (F (G PM))) (H (F (G PO)))) (I dy a4) (H (F Qg))
lemma dL:V uA tc 7:=Z (E (E (G PV))) dG
lemma dM:V uC tc 9:=d7 (a9 (H (F (G PM))) (F (F (G PO)))) (I dB (I dG (I dL a4))) (F (F Qg))
lemma dN:V uH tQ 9:=Z (G (G (H PV))) dM
lemma dP:V uI tQ 10:=d7 (a9 (F (F (G PM))) (E (F (G PO)))) (I dF (I dN a4)) (E (F Qg))
lemma dQ:V uN uO 10:=Z (H (G (H PV))) dP
lemma dR:V tm s8 5:=Z (F (G (H PV))) dp
lemma dS:V uQ uR 8:=d7 (a9 (E (F (G PM))) (G (E (G PO)))) (I (b5 (E (G (H PV))) dR) a4) (G (E Qg))
lemma dT:V uQ uT 8:=Z (G (H (H PV))) dS
lemma dU:V tL a3 5:=d7 (a9 (F (H (G PM))) (H (E (G PO)))) a4 (H (E Qg))
lemma dV:V uU uV 8:=d7 (a9 (G (E (G PM))) (F (E (G PO)))) (I (b7 3007 dU) a4) (F (E Qg))
lemma dW:V uX uY 8:=Z (H (H (H PV))) dV
lemma dX:V uQ ty 8:=d7 (a9 (E (F (G PM))) (G (E (G PO)))) (I (b5 (E (H (G PV))) dp) a4) (E (E Qg))
lemma dY:V vm vn 8:=Z (F (H (H PV))) dX
lemma d0:V vp tn 6:=Z (E (H (H PV))) dx
lemma ea:V uQ tn 6:=d7 (a9 (E (F (G PM))) (E (E (G PO)))) (I dp a4) (G (G Qh))
lemma eb:V vq tn 5:=Z (G (F (H PV))) dp
lemma ec:V vr tn 5:=Z (H (F (H PV))) dp
lemma ed:V vs tn 9:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (H (E (G PM))) (G (G (H PO)))) (I dS a4) (H (G Qh))) (c7 b9 (E (F (H PV))) (c0 (a9 (H (E (G PM))) (G (G (H PO)))) (I dT a4) (F (G Qh))) (c7 cV (G (E (H PV))) (c0 (a9 (H (E (G PM))) (H (G (H PO)))) (I dW a4) (E (G Qh))) (c7 cW (H (E (H PV))) (c0 (a9 (H (E (G PM))) (F (G (H PO)))) (I dY a4) (G (H Qh))) (c0 (a9 (H (E (G PM))) (E (G (H PO)))) (I d0 (I ea (I dp (I eb (I ec a4))))) (H (H Qh)))))))
lemma ee:V vB uO 9:=Z (F (E (H PV))) ed
lemma ef:V vC uO 6:=Z (E (E (H PV))) dj
lemma eg:V tq a3 6:=d7 (a9 (E (G (G PM))) (G (H (H PO)))) (I dU a4) (F (H Qh))
lemma eh:V vD a3 6:=Z (G (G (F PV))) eg
lemma ei:V vF uO 6:=Z (H (G (F PV))) ea
lemma ej:V vG uO 10:=d7 (a9 (F (E (G PM))) (H (H (H PO)))) (I ee (I ef (I (b7 2047 eh) (I ei a4)))) (E (H Qh))
lemma ek:V vN vO 6:=Z (F (G (F PV))) dj
lemma el:V vR vO 6:=Z (E (G (F PV))) dj
lemma em:V vS vO 8:=d7 (a9 (E (E (G PM))) (F (H (H PO)))) (I ek (I el a4)) (G (F Qh))
lemma en:V vW tn 8:=Z (G (H (F PV))) em
lemma eo:V vY tn 7:=Z (H (H (F PV))) dG
lemma ep:V td s8 7:=d7 (a9 (H (G (G PM))) (E (H (H PO)))) (I dj a4) (H (F Qh))
lemma er:V vZ tn 7:=Z (F (H (F PV))) ep
lemma es:V v5 tn 9:=d7 (a9 (G (G (H PM))) (G (F (H PO)))) (I en (I eo (I er a4))) (F (F Qh))
lemma et:V we uO 9:=Z (E (H (F PV))) es
lemma eu:V wg uO 9:=Z (G (F (F PV))) ed
lemma ev:V tS tn 6:=Z (H (F (F PV))) dx
lemma ew:V wi tn 6:=Z (F (F (F PV))) dj
lemma ex:V wj tn 5:=d7 (a9 (H (G (H PM))) (H (F (H PO)))) a4 (E (F Qh))
lemma ey:V s7 a3 5:=d7 (a9 (G (G (G PM))) (F (F (H PO)))) a4 (G (E Qh))
lemma ez:V vN a3 5:=Z (E (F (F PV))) ey
lemma eB:V wl a3 5:=Z (G (E (F PV))) ey
lemma eC:V wm a3 5:=d7 (a9 (F (G (H PM))) (E (F (H PO)))) a4 (H (E Qh))
lemma eD:V wp a3 5:=Z (H (E (F PV))) eC
lemma eE:V wq tn 9:=d7 (a9 (E (G (H PM))) (G (E (H PO)))) (I ev (I ew (I dp (I ex (I (b7 4094 ez) (I (b7 4094 eB) (I (b7 4094 eD) a4))))))) (F (E Qh))
lemma eF:V wq tc 9:=d7 (a9 (E (G (H PM))) (H (E (H PO)))) (I dB a4) (E (E Qh))
lemma eG:V wq s8 9:=Z (F (E (F PV))) eE
lemma eH:V wz tn 5:=Z (E (E (F PV))) dp
lemma eI:V wA uR 8:=d7 (a9 (G (H (H PM))) (F (E (H PO)))) (I (b5 (G (G (E PV))) eH) a4) (G (G Qi))
lemma eJ:V wE wF 8:=Z (H (G (E PV))) eI
lemma eK:V tm wG 5:=Z (F (G (E PV))) dp
lemma eL:V tq wH 8:=d7 (a9 (E (G (G PM))) (E (G (G PO)))) (I (b5 (E (G (E PV))) eK) a4) (H (G Qi))
lemma eM:V tq wI 8:=d7 (a9 (E (G (G PM))) (E (E (H PO)))) (I (b7 2815 dU) a4) (F (G Qi))
lemma eN:V wJ tr 8:=d7 (a9 (H (H (H PM))) (G (G (F PO)))) (I (b5 (G (H (G PV))) ev) a4) (E (G Qi))
lemma eO:V wN a3 5:=Z (G (H (E PV))) ey
lemma eP:V tS a3 5:=Z (H (H (E PV))) dU
lemma eQ:V wJ a3 7:=d7 (a9 (H (H (H PM))) (H (G (F PO)))) (I ez (I eO (I dU (I eP a4)))) (G (H Qi))
lemma eR:V wR a3 6:=d7 (a9 (F (H (H PM))) (F (G (F PO)))) (I eC a4) (H (H Qi))
lemma eS:V wU a3 6:=Z (F (H (E PV))) eR
lemma eT:V tm wV 5:=Z (E (H (E PV))) dp
lemma eU:V wq wV 9:=j8 (c7 cX (G (F (E PV))) (c0 (a9 (E (G (H PM))) (E (G (F PO)))) (I eJ a4) (F (H Qi))) (c7 cZ (H (F (E PV))) (c0 (a9 (E (G (H PM))) (H (E (H PO)))) (I eL a4) (E (H Qi))) (c7 dg (F (F (E PV))) (c0 (a9 (E (G (H PM))) (H (E (H PO)))) (I eM a4) (G (F Qi))) (c7 b3 (E (F (E PV))) (c0 (a9 (E (G (H PM))) (G (H (F PO)))) (I eN a4) (H (F Qi))) (c0 (a9 (E (G (H PM))) (H (H (F PO)))) (I (b7 3839 eQ) (I (b7 3839 eS) (I eT (I (b7 3839 ez) a4)))) (F (F Qi)))))))
lemma eV:V tN tM 6:=Z (G (E (E PV))) dx
lemma eW:V tq tM 8:=d7 (a9 (E (G (G PM))) (E (H (G PO)))) (I dx (I eV a4)) (E (F Qi))
lemma eX:V wq tM 9:=d7 (a9 (E (G (H PM))) (H (E (H PO)))) (I eW a4) (G (E Qi))
lemma eY:V wq wG 9:=Z (H (E (E PV))) eU
lemma eZ:V vN tQ 6:=Z (F (E (E PV))) dj
lemma fa:V vR tQ 6:=Z (E (E (E PV))) dj
lemma fb:V xB tQ 5:=d7 (a9 (E (H (H PM))) (F (H (F PO)))) a4 (H (E Qi))
lemma fc:V vS tQ 8:=d7 (a9 (E (E (G PM))) (E (H (F PO)))) (I eZ (I fa (I fb (I (b7 3071 eC) a4)))) (F (E Qi))
lemma fd:V xG vO 8:=Z (G (G (G PW))) fc
lemma fe:V wq vO 9:=d7 (a9 (E (G (H PM))) (G (F (F PO)))) (I fd a4) (E (E Qi))
lemma ff:V xG tQ 8:=Z (H (G (G PW))) em
lemma fg:V wq tQ 9:=d7 (a9 (E (G (H PM))) (G (F (F PO)))) (I ff a4) (G (G Qj))
lemma fh:V xJ a3 7:=Z (F (G (G PW))) eQ
lemma fj:V tN a3 5:=Z (E (G (G PW))) dU
lemma fk:V wq a3 9:=j8 (c7 b3 (G (H (G PW))) (t5 [] eE) (c7 cX (H (H (G PW))) (t5 [b3] eF) (c7 b8 (F (H (G PW))) (t5 [cX,b3] eG) (c7 cY (E (H (G PW))) (t5 [b8,cX,b3] eU) (c7 b9 (G (F (G PW))) (t5 [cY,b8,cX,b3] eX) (c7 cZ (H (F (G PW))) (t5 [b9,cY,b8,cX,b3] eY) (c7 cU (F (F (G PW))) (t5 [cZ,b9,cY,b8,cX,b3] fe) (c7 dg (E (F (G PW))) (t5 [cU,cZ,b9,cY,b8,cX,b3] fg) (c0 (a9 (E (G (H PM))) (H (F (F PO)))) (I eQ (I fh (I eS (I ez (I eO (I eB (I eD (I fj (I eP a4))))))))) (H (G Qj)))))))))))
lemma fl:V xO a3 9:=Z (G (E (G PW))) fk
lemma fm:V xP xQ 8:=Z (H (E (G PW))) fc
lemma fo:V tY a3 6:=d7 (a9 (G (F (G PM))) (F (F (F PO)))) (I ey a4) (F (G Qj))
lemma fp:V xS a3 6:=Z (F (E (G PW))) fo
lemma fq:V xT a3 5:=Z (E (E (G PW))) dU
lemma fr:V xV a3 6:=d7 (a9 (G (F (H PM))) (E (F (F PO)))) (I fq a4) (E (G Qj))
lemma fs:V xZ a3 6:=Z (G (G (H PW))) fr
lemma ft:V x3 a3 5:=Z (H (G (H PW))) ey
lemma fu:V yA a3 5:=Z (F (G (H PW))) eC
lemma fv:V yB a3 8:=d7 (a9 (H (F (H PM))) (G (E (F PO)))) (I fp (I fs (I eB (I ft (I fu a4))))) (G (H Qj))
lemma fw:V td a3 6:=d7 (a9 (H (G (G PM))) (H (E (F PO)))) (I ey a4) (H (H Qj))
lemma fx:V yG a3 6:=Z (E (G (H PW))) fw
lemma fy:V yI a3 6:=Z (G (H (H PW))) fw
lemma fz:V yJ a3 5:=Z (H (H (H PW))) dU
lemma fB:V yK a3 5:=Z (F (H (H PW))) dU
lemma fC:V yM a3 8:=d7 (a9 (F (F (H PM))) (F (E (F PO)))) (I fx (I fy (I fz (I fB a4)))) (F (H Qj))
lemma fD:V tq yQ 8:=d7 (a9 (E (G (G PM))) (E (H (G PO)))) (I (b5 (E (H (H PW))) dx) (I (b5 (E (H (H PW))) eV) a4)) (E (H Qj))
lemma fE:V yR tK 8:=Z (G (F (H PW))) fD
lemma fF:V tY yQ 8:=d7 (a9 (G (F (G PM))) (E (E (F PO)))) (I (b5 (E (H (H PW))) dx) a4) (G (F Qj))
lemma fG:V yS tK 8:=Z (H (F (H PW))) fF
lemma fH:V yT tK 8:=Z (F (F (H PW))) fF
lemma fI:V yU tQ 5:=Z (E (F (H PW))) fb
lemma fJ:V yW yQ 7:=d7 (a9 (E (F (H PM))) (G (G (E PO)))) (I (b5 (G (E (H PW))) fI) a4) (H (F Qj))
lemma fK:V y3 tK 7:=Z (H (E (H PW))) fJ
lemma fL:V y4 tK 10:=d7 (a9 (G (E (H PM))) (H (G (E PO)))) (I fE (I fG (I fH (I fK a4)))) (F (F Qj))
lemma fM:V zD tK 10:=Z (F (E (H PW))) fL
lemma fN:V tx te 8:=d7 (a9 (G (H (G PM))) (G (H (G PO)))) (I (b5 (E (E (H PW))) dR) a4) (E (F Qj))
lemma fP:V zE tj 8:=Z (G (G (F PW))) fN
lemma fQ:V wA ty 8:=d7 (a9 (G (H (H PM))) (F (E (H PO)))) (I (b5 (E (H (G PV))) eH) a4) (G (E Qj))
lemma fR:V zF tj 8:=Z (H (G (F PW))) fQ
lemma fS:V td zG 7:=d7 (a9 (H (G (G PM))) (E (H (H PO)))) (I (b5 (F (G (F PW))) dj) a4) (H (E Qj))
lemma fT:V zH tj 7:=Z (E (G (F PW))) fS
lemma fU:V zI tj 10:=d7 (a9 (H (E (H PM))) (F (G (E PO)))) (I fP (I ds (I fR (I fT a4)))) (F (E Qj))
lemma fV:V zD zM 10:=Z (G (H (F PW))) fU
lemma fW:V tx uR 8:=d7 (a9 (G (H (G PM))) (G (H (G PO)))) (I (b5 (E (G (H PV))) dR) a4) (E (E Qj))
lemma fX:V tx uT 8:=Z (H (H (F PW))) fW
lemma fY:V tx zN 8:=d7 (a9 (G (H (G PM))) (G (H (G PO)))) (I (b5 (F (H (F PW))) dR) a4) (O (G Qk))
lemma fZ:V tx zO 8:=d7 (a9 (G (H (G PM))) (G (H (G PO)))) (I (b5 (E (H (F PW))) eK) a4) (N (G Qk))
lemma f0:V tx zP 8:=Z (G (F (F PW))) fZ
lemma f1:V td zR 8:=d7 (a9 (H (G (G PM))) (E (G (E PO)))) (I (b7 4083 ey) a4) (O (O (H Qk)))
lemma f2:V zS zT 8:=Z (H (F (F PW))) f1
lemma ga:V tq zM 8:=d7 (a9 (E (G (G PM))) (G (H (E PO)))) (I (b5 (F (F (F PW))) dx) a4) (N (O (H Qk)))
lemma gb:V zV zW 8:=Z (E (F (F PW))) ga
lemma gc:V tx zX 7:=d7 (a9 (G (H (G PM))) (H (H (E PO)))) (I (b5 (G (E (F PW))) dR) a4) (N (H Qk))
lemma gf:V tx zW 7:=Z (H (E (F PW))) gc
lemma gg:V zY uO 6:=Z (F (E (F PW))) dx
lemma gh:V zD zW 10:=j8 (c7 cU (E (E (F PW))) (t5 [] (b5 (G (G (E PW))) fM)) (c7 cY (H (G (E PW))) (t5 [cU] (b5 (F (G (E PW))) fV)) (c7 b3 (E (G (E PW))) (c0 (a9 (F (E (H PM))) (F (H (E PO)))) (I (b5 (G (H (E PW))) fX) a4) (O (O (F Qk)))) (c7 b8 (H (H (E PW))) (c0 (a9 (F (E (H PM))) (F (H (E PO)))) (I (b5 (F (H (E PW))) fY) a4) (N (O (F Qk)))) (c7 cX (E (H (E PW))) (c0 (a9 (F (E (H PM))) (F (H (E PO)))) (I (b5 (G (F (E PW))) f0) a4) (N (F Qk))) (c7 cZ (H (F (E PW))) (c0 (a9 (F (E (H PM))) (E (H (E PO)))) (I (b5 (F (F (E PW))) f2) a4) (O (O (E Qk)))) (c0 (a9 (F (E (H PM))) (G (F (E PO)))) (I gb (I gf (I (b5 (E (F (E PW))) gg) a4))) (N (O (E Qk))))))))))
lemma gi:V wR zG 8:=d7 (a9 (F (H (H PM))) (H (F (E PO)))) (I (b7 4029 eC) a4) (N (E Qk))
lemma gj:V As At 8:=Z (G (E (E PW))) gi
lemma gk:V Au s8 6:=Z (H (E (E PW))) dx
lemma gl:V yK s8 6:=Z (F (E (E PW))) dx
lemma gm:V Av uO 6:=Z (E (E (E PW))) dx
lemma gn:V Aw uO 6:=Z (G (G (G PX))) dx
lemma gp:V Ax At 10:=d7 (a9 (E (E (H PM))) (F (F (E PO)))) (I gj (I (b5 (H (G (G PX))) gk) (I (b5 (H (G (G PX))) gl) (I (b5 (F (G (G PX))) gm) (I (b5 (F (G (G PX))) gn) a4))))) (G (G Ql))
lemma gq:V AC tc 7:=d7 (a9 (G (G (F PM))) (E (F (E PO)))) (I dz a4) (H (G Ql))
lemma gr:V wi tc 6:=Z (E (G (G PX))) dj
lemma gu:V AF tc 7:=d7 (a9 (H (G (F PM))) (G (E (E PO)))) (I gr a4) (F (G Ql))
lemma gv:V zS tc 7:=Z (G (H (G PX))) ep
lemma gw:V xT tc 6:=Z (H (H (G PX))) dx
lemma gx:V AJ tc 7:=d7 (a9 (F (G (F PM))) (H (E (E PO)))) (I gw a4) (E (G Ql))
lemma gy:V AN tc 9:=d7 (a9 (E (G (F PM))) (F (E (E PO)))) (I gq (I gu (I gv (I gx (I (b7 3967 fh) a4))))) (G (H Ql))
lemma gz:V AR s8 9:=Z (F (H (G PX))) gy
lemma gA:V AT s8 9:=Z (E (H (G PX))) gy
lemma gB:V AV a3 9:=Z (G (F (G PX))) fk
lemma gC:V AW s8 8:=Z (H (F (G PX))) em
lemma gD:V AX s8 9:=d7 (a9 (G (H (F PM))) (E (E (E PO)))) (I gC a4) (H (H Ql))
lemma gE:V Ba te 8:=Z (F (F (G PX))) fF
lemma gF:V Bc s8 8:=Z (E (F (G PX))) em
lemma gG:V tY tM 7:=d7 (a9 (G (F (G PM))) (H (F (G PO)))) (I dx a4) (F (H Ql))
lemma gH:V Ba s8 7:=Z (G (E (G PX))) gG
lemma gI:V Bd s8 7:=Z (H (E (G PX))) gG
lemma gJ:V Be s8 7:=Z (F (E (G PX))) gu
lemma gK:V Bf s8 7:=Z (E (E (G PX))) gu
lemma gL:V Bg s8 11:=j8 (c7 b9 (G (G (H PX))) (c0 (a9 (H (H (F PM))) (G (G (G PP)))) (I (b5 (F (H (F PW))) gz) a4) (E (H Ql))) (c7 cP (H (G (H PX))) (c0 (a9 (H (H (F PM))) (G (G (G PP)))) (I (b5 (F (G (H PX))) gz) a4) (G (F Ql))) (c7 cU (E (G (H PX))) (c0 (a9 (H (H (F PM))) (H (G (G PP)))) (I (b5 (G (H (H PX))) gA) a4) (H (F Ql))) (c7 cV (H (H (H PX))) (c0 (a9 (H (H (F PM))) (G (G (G PP)))) (I (b5 (F (H (H PX))) gz) a4) (F (F Ql))) (c7 cW (E (H (H PX))) (c0 (a9 (H (H (F PM))) (F (G (G PP)))) (I (b5 (F (G (F PW))) gz) (I (b5 (F (G (F PW))) gA) (I gi a4))) (E (F Ql))) (c7 cX (G (F (H PX))) (c0 (a9 (H (H (F PM))) (E (G (G PP)))) (I (b7 3965 gB) (I (b5 (E (E (H PW))) gD) (I dl (I gE a4)))) (G (E Ql))) (c0 (a9 (H (H (F PM))) (G (H (G PP)))) (I gz (I gA (I gC (I gF (I gH (I gI (I gJ (I gK a4)))))))) (H (E Ql)))))))))
lemma gM:V Bu tn 11:=Z (H (F (H PX))) gL
lemma gN:V Bv tn 12:=d7 (a9 (F (H (F PM))) (H (H (G PP)))) (I gM a4) (F (E Ql))
lemma gO:V xV tc 7:=d7 (a9 (G (F (H PM))) (F (H (G PP)))) (I gw a4) (E (E Ql))
lemma gP:V BA s8 7:=Z (F (F (H PX))) gO
lemma gQ:V BC a3 7:=Z (E (F (H PX))) eQ
lemma gR:V xB s8 5:=d7 (a9 (E (H (H PM))) (F (H (F PO)))) a4 (G (G Qm))
lemma gS:V BE s8 9:=d7 (a9 (E (H (F PM))) (E (H (G PP)))) (I gP (I (b7 4093 gQ) (I gk (I (b7 4093 fs) (I gR (I (b7 4093 eC) a4)))))) (H (G Qm))
lemma gT:V BE xQ 9:=d7 (a9 (E (H (F PM))) (G (F (G PP)))) (I fm a4) (F (G Qm))
lemma gU:V BM vO 7:=Z (G (E (H PX))) ep
lemma gV:V BO vO 9:=d7 (a9 (G (F (F PM))) (H (F (G PP)))) (I em (I gU a4)) (E (G Qm))
lemma gW:V BE tc 9:=Z (H (E (H PX))) gS
lemma gX:V xV zP 8:=d7 (a9 (G (F (H PM))) (F (F (G PP)))) (I (b5 (F (E (H PX))) gw) a4) (G (H Qm))
lemma gY:V BA uR 8:=Z (E (E (H PX))) gX
lemma gZ:V BR tQ 5:=Z (G (G (F PX))) gR
lemma hE:V xV BS 8:=d7 (a9 (G (F (H PM))) (E (F (G PP)))) (I (b5 (H (G (F PX))) gZ) a4) (H (H Qm))
lemma hH:V BA BU 8:=Z (F (G (F PX))) hE
lemma hI:V wJ BV 8:=d7 (a9 (H (H (H PM))) (G (E (G PP)))) (I (b5 (E (G (F PX))) ek) a4) (F (H Qm))
lemma hJ:V BX BV 8:=Z (G (H (F PX))) hI
lemma hQ:V BX ty 8:=Z (H (H (F PX))) eN
lemma hU:V vS tn 7:=d7 (a9 (E (E (G PM))) (H (E (G PP)))) (I (b7 4094 ez) a4) (E (H Qm))
lemma hV:V Av tn 6:=Z (F (H (F PX))) dx
lemma hW:V B7 tn 6:=Z (E (H (F PX))) dj
lemma hX:V BE tn 9:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (E (H (F PM))) (F (E (G PP)))) (I gY a4) (G (F Qm))) (c7 cP (G (F (F PX))) (c0 (a9 (E (H (F PM))) (F (E (G PP)))) (I hH a4) (H (F Qm))) (c7 cU (H (F (F PX))) (c0 (a9 (E (H (F PM))) (E (E (G PP)))) (I hJ a4) (F (F Qm))) (c7 cX (F (F (F PX))) (c0 (a9 (E (H (F PM))) (E (E (G PP)))) (I hQ a4) (E (F Qm))) (c0 (a9 (E (H (F PM))) (G (G (H PP)))) (I hU (I hV (I hW (I (b7 4094 fs) a4)))) (G (E Qm)))))))
lemma hY:V BO tQ 9:=d7 (a9 (G (F (F PM))) (H (G (H PP)))) (I fc a4) (H (E Qm))
lemma hZ:V Cd tn 7:=Z (E (F (F PX))) ep
lemma ia:V Ce a3 6:=Z (G (E (F PX))) fw
lemma ib:V Cf a3 6:=Z (H (E (F PX))) fw
lemma ic:V Cg tn 10:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (H (F (F PM))) (F (G (H PP)))) (I (b5 (E (G (H PV))) gS) a4) (F (E Qm))) (c7 cP (G (F (F PX))) (c0 (a9 (H (F (F PM))) (F (G (H PP)))) (I (b5 (F (E (F PX))) gT) a4) (E (E Qm))) (c7 cU (H (F (F PX))) (c0 (a9 (H (F (F PM))) (E (G (H PP)))) (I (b5 (E (G (F PX))) gV) a4) (G (G Qn))) (c7 cX (F (F (F PX))) (c0 (a9 (H (F (F PM))) (F (G (H PP)))) (I (b5 (E (E (F PX))) gW) a4) (H (G Qn))) (c7 cY (G (G (E PX))) (c0 (a9 (H (F (F PM))) (F (G (H PP)))) (I (b5 (G (H (G PV))) hX) a4) (F (G Qn))) (c7 dg (H (G (E PX))) (c0 (a9 (H (F (F PM))) (E (G (H PP)))) (I (b5 (F (G (E PX))) hY) a4) (E (G Qn))) (c0 (a9 (H (F (F PM))) (G (H (H PP)))) (I hX (I hZ (I hV (I (b7 4094 ia) (I (b7 4094 ib) a4))))) (G (H Qn)))))))))
lemma ie:V Cn uO 10:=Z (E (G (E PX))) ic
lemma ig:V we tn 9:=Z (G (H (E PX))) es
lemma ii:V Cp tn 10:=d7 (a9 (F (F (F PM))) (H (H (H PP)))) (I ig a4) (H (H Qn))
lemma ij:V Ct s8 8:=Z (H (H (E PX))) eW
lemma ik:V yM s8 9:=d7 (a9 (F (F (H PM))) (F (H (H PP)))) (I ij a4) (F (H Qn))
lemma il:V Cp s8 10:=d7 (a9 (F (F (F PM))) (E (H (H PP)))) (I ik a4) (E (H Qn))
lemma im:V Ax a3 9:=Z (F (H (E PX))) fk
lemma io:V Cp xQ 10:=d7 (a9 (F (F (F PM))) (G (F (H PP)))) (I (b7 4087 im) a4) (G (F Qn))
lemma ip:V Cx vO 8:=Z (E (H (E PX))) fc
lemma iq:V v5 vO 9:=d7 (a9 (G (G (H PM))) (H (F (H PP)))) (I ip a4) (H (F Qn))
lemma ir:V we vO 9:=Z (G (F (E PX))) iq
lemma it:V Cp vO 10:=d7 (a9 (F (F (F PM))) (H (H (H PP)))) (I ir a4) (F (F Qn))
lemma iu:V we tc 9:=Z (H (F (E PX))) iq
lemma iv:V tq uR 8:=d7 (a9 (E (G (G PM))) (E (G (G PO)))) (I (b5 (E (G (H PV))) dR) a4) (E (F Qn))
lemma iw:V tq uT 8:=d7 (a9 (E (G (G PM))) (G (H (E PO)))) (I (b5 (F (F (E PX))) dx) a4) (G (E Qn))
lemma ix:V Cz BU 8:=Z (E (F (E PX))) fZ
lemma iy:V vZ ty 8:=Z (G (E (E PX))) dl
lemma iz:V CA tn 6:=Z (H (E (E PX))) dj
lemma iA:V CB tn 5:=Z (F (E (E PX))) gR
lemma iB:V yU tn 5:=Z (E (E (E PX))) gR
lemma iC:V uC tn 9:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (H (F (G PM))) (F (F (H PP)))) (I iv a4) (H (E Qn))) (c7 b9 (E (F (H PV))) (c0 (a9 (H (F (G PM))) (F (F (H PP)))) (I iw a4) (F (E Qn))) (c7 cP (G (F (F PX))) (c0 (a9 (H (F (G PM))) (E (F (H PP)))) (I ix a4) (E (E Qn))) (c7 cX (F (F (F PX))) (c0 (a9 (H (F (G PM))) (G (E (H PP)))) (I iy a4) (G (G Qo))) (c0 (a9 (H (F (G PM))) (H (E (H PP)))) (I er (I iz (I dp (I eH (I iA (I iB (I ex a4))))))) (H (G Qo)))))))
lemma iD:V zD tc 9:=Z (G (G (G PY))) iC
lemma iE:V Cp tc 10:=d7 (a9 (F (F (F PM))) (F (E (H PP)))) (I iu (I iD a4)) (F (G Qo))
lemma iH:V yM wV 9:=Z (H (G (G PY))) ik
lemma iI:V zD wV 9:=Z (F (G (G PY))) iC
lemma iJ:V Cp wV 10:=d7 (a9 (F (F (F PM))) (E (E (H PP)))) (I iH (I iI a4)) (E (G Qo))
lemma iK:V uC a3 8:=d7 (a9 (H (F (G PM))) (G (G (F PP)))) (I eg (I fo a4)) (G (H Qo))
lemma iM:V zD a3 8:=Z (E (G (G PY))) iK
lemma iN:V CK a3 7:=Z (G (H (G PY))) eQ
lemma iO:V CL wG 8:=d7 (a9 (E (F (F PM))) (H (G (F PP)))) (I (b7 3583 iN) a4) (H (H Qo))
lemma iP:V zS a3 6:=Z (H (H (G PY))) fw
lemma iQ:V CQ wG 5:=Z (F (H (G PY))) gR
lemma iR:V Cp wG 10:=d7 (a9 (F (F (F PM))) (F (G (F PP)))) (I (b7 3583 im) (I (b7 3583 fC) (I (b7 3583 iM) (I iO (I (b7 3583 fy) (I (b7 3583 iP) (I eK (I iQ a4)))))))) (F (H Qo))
lemma iS:V uC tM 9:=d7 (a9 (H (F (G PM))) (F (F (H PP)))) (I eW a4) (E (H Qo))
lemma iT:V zD uO 9:=Z (E (H (G PY))) iS
lemma iU:V Cp uO 10:=d7 (a9 (F (F (F PM))) (E (G (F PP)))) (I iT (I et a4)) (G (F Qo))
lemma iV:V zV a3 6:=Z (G (F (G PY))) eg
lemma iW:V CV a3 6:=Z (H (F (G PY))) fo
lemma iX:V Cp a3 10:=j8 (c7 b3 (G (H (G PW))) (t5 [] ii) (c7 b8 (F (H (G PW))) (t5 [b3] il) (c7 cP (F (F (G PY))) (t5 [b8,b3] io) (c7 cU (F (F (G PW))) (t5 [cP,b8,b3] it) (c7 cX (H (H (G PW))) (t5 [cU,cP,b8,b3] iE) (c7 cY (E (H (G PW))) (t5 [cX,cU,cP,b8,b3] iJ) (c7 cZ (H (F (G PW))) (t5 [cY,cX,cU,cP,b8,b3] iR) (c7 dh (E (F (G PY))) (t5 [cZ,cY,cX,cU,cP,b8,b3] iU) (c0 (a9 (F (F (F PM))) (G (H (F PP)))) (I im (I fC (I iM (I iV (I iW a4))))) (H (F Qo)))))))))))
lemma iY:V CY a3 10:=Z (G (E (G PY))) iX
lemma iZ:V vD wV 8:=Z (H (E (G PY))) eW
lemma ja:V CZ wV 9:=d7 (a9 (G (E (F PM))) (H (H (F PP)))) (I iZ a4) (F (F Qo))
lemma jb:V C3 uO 9:=Z (F (E (G PY))) ja
lemma jc:V C4 uO 10:=d7 (a9 (H (E (F PM))) (F (H (F PP)))) (I jb a4) (E (F Qo))
lemma jd:V C8 tn 10:=d7 (a9 (F (E (F PM))) (E (H (F PP)))) (I ed a4) (G (E Qo))
lemma je:V Dd uO 10:=Z (E (E (G PY))) jd
lemma jf:V De tn 8:=d7 (a9 (E (E (F PM))) (G (F (F PP)))) (I ea a4) (H (E Qo))
lemma jg:V Dj s8 7:=Z (G (G (H PY))) dG
lemma jh:V Dk s8 8:=d7 (a9 (G (G (E PM))) (H (F (F PP)))) (I jg (I ep a4)) (F (E Qo))
lemma ji:V Do tn 8:=Z (H (G (H PY))) jh
lemma jj:V Dp tn 10:=d7 (a9 (H (G (E PM))) (F (F (F PP)))) (I (b7 4094 fk) (I jf (I ji a4))) (E (E Qo))
lemma jk:V Ds uO 10:=Z (F (G (H PY))) jj
lemma jl:V tq ty 8:=d7 (a9 (E (G (G PM))) (E (H (G PO)))) (I (b5 (E (E (F PX))) dy) (I (b5 (E (E (F PX))) dz) a4)) (G (G Qp))
lemma jm:V Dt Du 8:=Z (E (G (H PY))) jl
lemma jn:V tP Du 8:=Z (G (H (H PY))) jl
lemma jo:V DB tQ 6:=Z (H (H (H PY))) dx
lemma jp:V DC DD 6:=Z (F (H (H PY))) dx
lemma jq:V DF Du 10:=d7 (a9 (F (G (E PM))) (E (F (F PP)))) (I jm (I jn (I (b5 (E (H (H PY))) jo) (I (b5 (G (F (H PY))) jp) a4)))) (H (G Qp))
lemma jr:V DK Du 10:=Z (H (F (H PY))) jq
lemma js:V DL DM 10:=Z (F (F (H PY))) dv
lemma jt:V vS DN 8:=d7 (a9 (E (E (G PM))) (G (E (F PP)))) (I (b5 (E (F (H PY))) ek) a4) (F (G Qp))
lemma ju:V Cx DO 8:=Z (G (E (H PY))) jt
lemma jv:V vS DP 8:=d7 (a9 (E (E (G PM))) (G (E (F PP)))) (I (b5 (H (E (H PY))) eZ) a4) (E (G Qp))
lemma jw:V vS DO 8:=Z (F (E (H PY))) jv
lemma jx:V wA Ck 8:=d7 (a9 (G (H (H PM))) (H (E (F PP)))) (I (b5 (E (E (H PY))) iA) a4) (G (H Qp))
lemma jy:V wA DO 8:=Z (G (G (F PY))) jx
lemma jz:V DR tQ 8:=Z (H (G (F PY))) em
lemma jA:V DT DO 10:=d7 (a9 (E (G (E PM))) (F (E (F PP)))) (I ju (I jw (I jy (I (b5 (F (G (F PY))) jz) a4)))) (H (H Qp))
lemma jB:V wq yQ 10:=Z (E (G (F PY))) gp
lemma jC:V DT DP 10:=Z (G (H (F PY))) jA
lemma jD:V DT Ck 10:=Z (H (H (F PY))) jA
lemma jE:V AC DY 8:=d7 (a9 (G (G (F PM))) (E (E (F PP)))) (I (b5 (F (H (F PY))) dz) a4) (F (H Qp))
lemma jF:V AC DZ 8:=d7 (a9 (G (G (F PM))) (G (G (E PP)))) (I (b7 2559 fj) a4) (E (H Qp))
lemma jG:V AC BS 8:=Z (E (H (F PY))) jF
lemma jH:V wJ Ck 8:=d7 (a9 (H (H (H PM))) (H (G (E PP)))) (I (b5 (F (G (E PX))) eZ) (I (b5 (F (G (E PX))) dD) a4)) (G (F Qp))
lemma jI:V xJ DP 8:=Z (G (F (F PY))) jH
lemma jJ:V wl tQ 6:=Z (H (F (F PY))) dj
lemma jK:V EC tQ 6:=Z (F (F (F PY))) dx
lemma jL:V AJ a3 6:=d7 (a9 (F (G (F PM))) (F (G (E PP)))) (I fq a4) (H (F Qp))
lemma jM:V AN tQ 9:=j8 (c7 cX (E (F (F PY))) (c0 (a9 (E (G (F PM))) (E (G (E PP)))) (I jE a4) (F (F Qp))) (c7 cZ (G (E (F PY))) (c0 (a9 (E (G (F PM))) (E (G (E PP)))) (I jF a4) (E (F Qp))) (c7 dh (H (E (F PY))) (c0 (a9 (E (G (F PM))) (E (G (E PP)))) (I jG a4) (G (E Qp))) (c7 b8 (F (E (F PY))) (c0 (a9 (E (G (F PM))) (G (H (E PP)))) (I jI a4) (H (E Qp))) (c0 (a9 (E (G (F PM))) (H (H (E PP)))) (I jJ (I jK (I (b7 3071 jL) (I (b7 3071 fj) (I (b7 3071 fq) a4))))) (F (E Qp)))))))
lemma jN:V tY DY 8:=d7 (a9 (G (F (G PM))) (E (E (F PO)))) (I (b5 (F (H (F PY))) dy) a4) (E (E Qp))
lemma jO:V tq DZ 8:=Z (E (E (F PY))) eM
lemma jP:V tq tQ 7:=d7 (a9 (E (G (G PM))) (F (H (E PP)))) (I (b7 3071 dU) a4) (G (G Qq))
lemma jQ:V EH tQ 5:=Z (G (G (E PY))) ex
lemma jR:V uC tQ 9:=j8 (c7 cX (E (F (F PY))) (c0 (a9 (H (F (G PM))) (E (H (E PP)))) (I jN a4) (H (G Qq))) (c7 cY (H (G (E PY))) (c0 (a9 (H (F (G PM))) (F (F (H PP)))) (I eM a4) (F (G Qq))) (c7 cZ (G (E (F PY))) (c0 (a9 (H (F (G PM))) (F (F (H PP)))) (I jO a4) (E (G Qq))) (c7 b3 (F (G (E PY))) (c0 (a9 (H (F (G PM))) (G (F (E PP)))) (I jx a4) (G (H Qq))) (c0 (a9 (H (F (G PM))) (H (F (E PP)))) (I jP (I jQ (I fb (I fI (I (b7 3071 ey) a4))))) (H (H Qq)))))))
lemma jS:V EL tQ 9:=Z (E (G (E PY))) jR
lemma jT:V EN a3 9:=Z (G (H (E PY))) fk
lemma jU:V wR Bl 8:=d7 (a9 (F (H (H PM))) (H (F (E PO)))) (I (b7 4085 eC) a4) (F (H Qq))
lemma jV:V EO uR 8:=Z (H (H (E PY))) jU
lemma jW:V EO BV 8:=Z (F (H (E PY))) jU
lemma jX:V tq wF 8:=d7 (a9 (E (G (G PM))) (G (H (E PO)))) (I (b5 (E (H (E PY))) dy) a4) (E (H Qq))
lemma jY:V Dt uY 8:=Z (G (F (E PY))) jX
lemma jZ:V EQ vn 8:=Z (H (F (E PY))) ga
lemma j3:V ER tn 7:=Z (F (F (E PY))) jP
lemma j4:V Dt a3 6:=Z (E (F (E PY))) eg
lemma j5:V ES tn 9:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (G (H (E PM))) (F (F (E PP)))) (I jV a4) (G (F Qq))) (c7 cU (H (F (F PX))) (c0 (a9 (G (H (E PM))) (F (F (E PP)))) (I jW a4) (H (F Qq))) (c7 cV (G (E (H PV))) (c0 (a9 (G (H (E PM))) (E (F (E PP)))) (I jY a4) (F (F Qq))) (c7 cW (H (E (H PV))) (c0 (a9 (G (H (E PM))) (G (E (E PP)))) (I jZ a4) (E (F Qq))) (c0 (a9 (G (H (E PM))) (H (E (E PP)))) (I j3 (I (b7 4094 j4) (I eb (I (b7 4094 eD) a4)))) (G (E Qq)))))))
lemma j7:V ES tQ 9:=Z (G (E (E PY))) j5
lemma kc:V BM DM 8:=Z (H (E (E PY))) dl
lemma kd:V wN s8 6:=Z (F (E (E PY))) dj
lemma ke:V wJ te 8:=d7 (a9 (H (H (H PM))) (F (E (E PP)))) (I (b5 (H (G (G PV))) dy) (I (b5 (E (E (H PW))) kd) a4)) (H (E Qq))
lemma kf:V E7 DM 8:=Z (E (E (E PY))) ke
lemma kg:V E8 DM 8:=Z (G (G (G PZ))) eN
lemma kh:V Dt DM 8:=Z (H (G (G PZ))) dq
lemma kk:V DF DM 10:=d7 (a9 (F (G (E PM))) (E (E (E PP)))) (I kc (I kf (I kg (I kh (I (b5 (F (G (G PZ))) dC) a4))))) (F (E Qq))
lemma kl:V DK Fw 10:=Z (E (G (G PZ))) kk
lemma km:V Fx Fy 8:=Z (G (H (G PZ))) jt
lemma kn:V xT tM 6:=Z (H (H (G PZ))) dx
lemma ko:V xV Fz 8:=d7 (a9 (G (F (H PM))) (F (F (G PP)))) (I (b5 (F (H (G PZ))) kn) a4) (E (E Qq))
lemma kp:V FA Fy 8:=Z (E (H (G PZ))) ko
lemma kq:V FB Fy 8:=Z (G (F (G PZ))) jH
lemma kr:V wJ FD 8:=d7 (a9 (H (H (H PM))) (G (G (G PQ)))) (I (b5 (H (F (G PZ))) kd) a4) (G (G Qr))
lemma ks:V CK Fy 8:=Z (F (F (G PZ))) kr
lemma kt:V vS FD 8:=d7 (a9 (E (E (G PM))) (H (G (G PQ)))) (I (b5 (H (F (G PZ))) gR) a4) (H (G Qr))
lemma ku:V FH Fy 8:=Z (E (F (G PZ))) kt
lemma kv:V FI Fy 10:=d7 (a9 (H (H (E PM))) (F (G (G PQ)))) (I km (I kp (I kq (I ks (I ku a4))))) (F (G Qr))
lemma kx:V FM tK 8:=Z (G (E (G PZ))) fF
lemma ky:V zF tK 8:=Z (H (E (G PZ))) fQ
lemma kz:V FN tK 8:=Z (F (E (G PZ))) fQ
lemma kA:V Dd tK 11:=d7 (a9 (F (H (E PM))) (E (G (G PQ)))) (I (b5 (E (E (G PZ))) eu) (I kx (I ky (I kz a4)))) (E (G Qr))
lemma kB:V FR FT 11:=Z (G (G (H PZ))) kA
lemma kC:V FU Fw 8:=Z (H (G (H PZ))) eN
lemma kD:V FV Fw 8:=Z (F (G (H PZ))) fQ
lemma kE:V FW Fw 8:=Z (E (G (H PZ))) gi
lemma kF:V FX DD 8:=Z (G (H (H PZ))) eW
lemma kG:V FY Fw 10:=d7 (a9 (E (H (E PM))) (G (H (G PQ)))) (I kC (I kD (I kE (I (b5 (H (H (H PZ))) kF) a4)))) (G (H Qr))
lemma kH:V wq F2 10:=Z (F (H (H PZ))) kG
lemma kI:V Ax zX 10:=Z (E (H (H PZ))) kG
lemma kJ:V FB DP 8:=Z (G (F (H PZ))) kr
lemma kK:V FH DP 8:=Z (H (F (H PZ))) kt
lemma kL:V Fx tQ 8:=Z (F (F (H PZ))) fc
lemma kM:V FI DP 10:=d7 (a9 (H (H (E PM))) (H (H (G PQ)))) (I kJ (I kK (I (b5 (H (E (H PY))) kL) a4))) (H (H Qr))
lemma kN:V FI F5 10:=Z (E (F (H PZ))) kM
lemma kO:V wA BU 8:=Z (G (E (H PZ))) eI
lemma kP:V wA DY 8:=d7 (a9 (G (H (H PM))) (F (H (G PQ)))) (I (b5 (H (E (H PZ))) fb) a4) (F (H Qr))
lemma kQ:V F6 BV 8:=Z (F (E (H PZ))) kP
lemma kR:V F7 a3 5:=Z (E (E (H PZ))) ey
lemma kS:V DT tn 9:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (E (G (E PM))) (E (H (G PQ)))) (I eI a4) (E (H Qr))) (c7 cP (G (F (F PX))) (c0 (a9 (E (G (E PM))) (E (H (G PQ)))) (I kO a4) (G (F Qr))) (c7 cU (H (F (F PX))) (c0 (a9 (E (G (E PM))) (G (F (G PQ)))) (I kQ a4) (H (F Qr))) (c7 cX (F (F (F PX))) (c0 (a9 (E (G (E PM))) (E (H (G PQ)))) (I fQ a4) (F (F Qr))) (c0 (a9 (E (G (E PM))) (H (F (G PQ)))) (I hU (I eH (I iA (I iB (I (b7 4094 ez) (I (b7 4094 eB) (I (b7 4094 kR) (I (b7 4094 fu) (I (b7 4094 eD) a4))))))))) (E (F Qr)))))))
lemma kT:V DT tc 9:=Z (G (G (F PZ))) kS
lemma kU:V DT s8 9:=Z (H (G (F PZ))) kS
lemma kV:V DT wV 9:=Z (F (G (F PZ))) kS
lemma kW:V DT xQ 9:=Z (E (G (F PZ))) kS
lemma kX:V DT wG 9:=Z (G (H (F PZ))) kS
lemma kY:V Gd vO 8:=Z (H (H (F PZ))) em
lemma kZ:V DT vO 9:=d7 (a9 (E (G (E PM))) (F (F (G PQ)))) (I em (I kY a4)) (G (E Qr))
lemma la:V DT tQ 9:=Z (F (H (F PZ))) kZ
lemma lc:V DT a3 9:=j8 (c7 b3 (G (H (G PW))) (t5 [] kS) (c7 cX (H (H (G PW))) (t5 [b3] kT) (c7 b8 (F (H (G PW))) (t5 [cX,b3] kU) (c7 cY (E (H (G PW))) (t5 [b8,cX,b3] kV) (c7 cP (F (F (G PY))) (t5 [cY,b8,cX,b3] kW) (c7 cZ (H (F (G PW))) (t5 [cP,cY,b8,cX,b3] kX) (c7 cU (F (F (G PW))) (t5 [cZ,cP,cY,b8,cX,b3] kZ) (c7 dg (E (F (G PW))) (t5 [cU,cZ,cP,cY,b8,cX,b3] la) (c0 (a9 (E (G (E PM))) (E (F (G PQ)))) (I ez (I eB (I ft (I kR (I eC (I fu (I eD a4))))))) (H (E Qr)))))))))))
lemma ld:V Gi tc 10:=d7 (a9 (G (F (E PM))) (G (E (G PQ)))) (I (b7 3967 lc) a4) (F (E Qr))
lemma lf:V Gi wV 10:=Z (E (H (F PZ))) ld
lemma lg:V Gi wG 10:=Z (G (F (F PZ))) ld
lemma lh:V wJ Bm 8:=d7 (a9 (H (H (H PM))) (G (E (G PP)))) (I (b5 (H (F (F PZ))) ek) a4) (E (E Qr))
lemma li:V wJ uR 8:=d7 (a9 (H (H (H PM))) (G (G (F PO)))) (I (b5 (G (G (E PV))) ev) a4) (G (G Qs))
lemma lj:V wJ Gl 8:=Z (F (F (F PZ))) li
lemma lk:V BC DN 8:=Z (E (F (F PZ))) jH
lemma ll:V zV vO 7:=Z (G (E (F PZ))) jP
lemma lm:V Gm vO 6:=Z (H (E (F PZ))) dx
lemma ln:V Gn vO 9:=j8 (c7 b3 (F (E (F PZ))) (c0 (a9 (H (F (E PM))) (H (E (G PQ)))) (I hI a4) (H (G Qs))) (c7 b8 (E (E (F PZ))) (c0 (a9 (H (F (E PM))) (H (E (G PQ)))) (I lh a4) (F (G Qs))) (c7 b9 (G (G (E PZ))) (c0 (a9 (H (F (E PM))) (H (E (G PQ)))) (I lj a4) (E (G Qs))) (c7 cX (H (G (E PZ))) (c0 (a9 (H (F (E PM))) (F (E (G PQ)))) (I lk a4) (G (H Qs))) (c0 (a9 (H (F (E PM))) (E (E (G PQ)))) (I ll (I ek (I lm a4))) (H (H Qs)))))))
lemma lp:V DF s8 9:=Z (F (G (E PZ))) ln
lemma lq:V Gs s8 9:=Z (E (G (E PZ))) ed
lemma lr:V ES s8 9:=Z (G (H (E PZ))) j5
lemma lu:V FY a3 9:=Z (H (H (E PZ))) fk
lemma lv:V Gu tM 8:=Z (F (H (E PZ))) eW
lemma lw:V Gn tM 9:=d7 (a9 (H (F (E PM))) (G (G (H PQ)))) (I lv a4) (F (H Qs))
lemma lx:V DF tn 9:=Z (E (H (E PZ))) lw
lemma ly:V Gw s8 5:=Z (G (F (E PZ))) dp
lemma lz:V Gx s8 5:=Z (H (F (E PZ))) ex
lemma lA:V Gn s8 9:=d7 (a9 (H (F (E PM))) (H (G (H PQ)))) (I (b7 4093 gQ) (I kd (I ly (I lz (I (b7 4093 ez) (I (b7 4093 dU) (I (b7 4093 fq) a4))))))) (E (H Qs))
lemma lB:V DK vO 9:=Z (F (F (E PZ))) lA
lemma lC:V zV tn 8:=Z (E (F (E PZ))) dB
lemma lD:V Gz tn 7:=Z (G (E (E PZ))) gx
lemma lE:V Gn tn 9:=d7 (a9 (H (F (E PM))) (F (G (H PQ)))) (I lC (I lD (I (b7 4094 eQ) (I (b7 4094 gQ) a4)))) (G (F Qs))
lemma lF:V DF DD 9:=Z (H (E (E PZ))) lE
lemma lG:V GE GF 9:=Z (F (E (E PZ))) iS
lemma lH:V DF GF 9:=Z (E (E (E PZ))) lw
lemma lI:V DK GF 9:=Z (G (G (G Qa))) lw
lemma lJ:V GI tn 9:=d7 (a9 (F (F (E PM))) (E (G (H PQ)))) (I lC a4) (H (F Qs))
lemma lK:V GN GF 9:=Z (H (G (G Qa))) lJ
lemma lL:V GP GF 9:=Z (F (G (G Qa))) lJ
lemma lM:V DF vO 9:=Z (E (G (G Qa))) lA
lemma lN:V GE vO 9:=Z (G (H (G Qa))) jR
lemma lO:V vD xQ 7:=Z (H (H (G Qa))) jP
lemma lP:V GS xQ 6:=Z (F (H (G Qa))) dj
lemma lQ:V GI xQ 9:=d7 (a9 (F (F (E PM))) (G (H (H PQ)))) (I lO (I lP (I (b7 4087 iW) a4))) (F (F Qs))
lemma lR:V GN tc 9:=Z (E (H (G Qa))) lQ
lemma lS:V GP tc 9:=Z (G (F (G Qa))) lQ
lemma lT:V DF tQ 9:=Z (H (F (G Qa))) lE
lemma lU:V Fx vO 8:=Z (F (F (G Qa))) em
lemma lV:V GU vO 9:=d7 (a9 (E (F (E PM))) (H (H (H PQ)))) (I lU a4) (E (F Qs))
lemma lW:V GY tQ 9:=Z (E (F (G Qa))) lV
lemma lX:V GP tQ 9:=Z (G (E (G Qa))) lJ
lemma lY:V ES vO 9:=Z (H (E (G Qa))) j5
lemma lZ:V E8 a3 7:=Z (F (E (G Qa))) eQ
lemma ma:V G0 a3 7:=Z (E (E (G Qa))) eQ
lemma mb:V G1 vO 11:=j8 (c7 b3 (F (E (F PZ))) (c0 (a9 (G (E (E PM))) (F (H (H PQ)))) (I (b5 (G (G (H Qa))) lx) a4) (G (E Qs))) (c7 b8 (E (E (F PZ))) (c0 (a9 (G (E (E PM))) (E (H (H PQ)))) (I (b5 (H (F (F PZ))) lB) a4) (H (E Qs))) (c7 cV (H (G (H Qa))) (c0 (a9 (G (E (E PM))) (F (H (H PQ)))) (I (b5 (F (G (H Qa))) lF) a4) (F (E Qs))) (c7 cW (E (G (H Qa))) (c0 (a9 (G (E (E PM))) (G (F (H PQ)))) (I (b5 (G (H (H Qa))) lG) (I (b5 (G (H (H Qa))) lH) (I (b5 (G (H (H Qa))) lI) (I (b5 (G (H (H Qa))) lK) (I (b5 (G (H (H Qa))) lL) a4))))) (E (E Qs))) (c7 cX (H (G (E PZ))) (c0 (a9 (G (E (E PM))) (H (F (H PQ)))) (I (b5 (E (F (H PY))) lM) (I (b5 (E (F (H PY))) lB) (I (b5 (E (F (H PY))) lN) (I (b7 3951 lu) (I (b5 (H (H (H Qa))) lR) (I (b5 (H (H (H Qa))) lS) a4)))))) (O (G Qt))) (c7 dg (F (H (H Qa))) (c0 (a9 (G (E (E PM))) (F (F (H PQ)))) (I (b5 (F (G (G PZ))) lT) (I (b5 (E (H (H Qa))) lB) (I (b5 (F (G (G PZ))) j7) (I (b7 3055 lu) (I (b5 (F (G (G PZ))) lW) (I (b5 (F (G (G PZ))) lX) a4)))))) (N (G Qt))) (c0 (a9 (G (E (E PM))) (E (F (H PQ)))) (I lM (I lB (I lN (I lY (I fd (I (b7 4079 lZ) (I (b7 4079 ma) a4))))))) (O (H Qt)))))))))
lemma md:V Hl a3 10:=Z (G (F (H Qa))) iX
lemma me:V ES wV 9:=Z (H (F (H Qa))) j5
lemma mf:V DL a3 8:=Z (F (F (H Qa))) fC
lemma mg:V Hm a3 8:=Z (E (F (H Qa))) fC
lemma mh:V vS a3 6:=d7 (a9 (E (E (G PM))) (G (E (H PQ)))) (I ez a4) (N (H Qt))
lemma mi:V Fx a3 6:=Z (G (E (H Qa))) mh
lemma mj:V Hn wV 6:=Z (H (E (H Qa))) ea
lemma mk:V Ho wV 10:=d7 (a9 (H (E (E PM))) (H (E (H PQ)))) (I me (I (b7 3839 mf) (I (b7 3839 mg) (I (b7 3839 mi) (I (b7 3839 j4) (I mj a4)))))) (O (F Qt))
lemma ml:V DF wV 9:=Z (F (E (H Qa))) lA
lemma mm:V Gs wV 9:=Z (E (E (H Qa))) ed
lemma mo:V Ht wV 12:=j8 (c7 cW (G (G (F Qa))) (c0 (a9 (F (E (E PM))) (F (E (H PQ)))) (I (b5 (H (G (F Qa))) lf) a4) (N (F Qt))) (c7 cX (G (F (E PV))) (c0 (a9 (F (E (E PM))) (F (E (H PQ)))) (I (b5 (F (G (F Qa))) lf) a4) (O (O (E Qt)))) (c7 cZ (H (F (E PV))) (c0 (a9 (F (E (E PM))) (F (E (H PQ)))) (I (b5 (E (G (E PV))) lg) a4) (N (O (E Qt)))) (c7 dg (F (F (E PV))) (c0 (a9 (F (E (E PM))) (F (E (H PQ)))) (I (b5 (E (G (F Qa))) lf) a4) (N (E Qt))) (c7 b8 (G (H (F Qa))) (c0 (a9 (F (E (E PM))) (E (E (H PQ)))) (I (b5 (H (F (G PZ))) lp) (I (b5 (H (F (G PZ))) lq) (I (b5 (H (F (G PZ))) lr) (I (b7 3837 lu) (I kt a4))))) (G (G Qu))) (c7 cU (H (H (F Qa))) (c0 (a9 (F (E (E PM))) (G (G (F PQ)))) (I (b5 (F (H (F Qa))) mb) a4) (H (G Qu))) (c0 (a9 (F (E (E PM))) (H (G (F PQ)))) (I (b7 3839 md) (I mk (I ml (I mm (I (b7 3839 lc) (I (b7 3839 gB) (I (b7 3839 lu) a4))))))) (F (G Qu)))))))))
lemma mq:V Ht wG 12:=Z (E (H (F Qa))) mo
lemma mr:V HF HG 10:=Z (G (F (F Qa))) dv
lemma ms:V vS Ck 8:=d7 (a9 (E (E (G PM))) (F (H (H PO)))) (I (b5 (F (G (E PX))) eZ) (I (b5 (F (G (E PX))) fa) a4)) (E (G Qu))
lemma mt:V HH HB 8:=Z (H (F (F Qa))) ms
lemma mu:V F6 HB 8:=Z (F (F (F Qa))) jx
lemma mv:V GS wV 6:=Z (E (F (F Qa))) dj
lemma mw:V HI wV 6:=Z (G (E (F Qa))) dj
lemma mx:V Ax HB 10:=d7 (a9 (E (E (H PM))) (F (G (F PQ)))) (I mt (I mu (I (b5 (H (E (F Qa))) mv) (I (b5 (H (E (F Qa))) mw) a4)))) (G (H Qu))
lemma my:V HK HL 10:=Z (F (E (F Qa))) dv
lemma mz:V HM Fw 11:=d7 (a9 (E (E (E PM))) (E (G (F PQ)))) (I kG a4) (H (H Qu))
lemma mA:V HR zM 11:=Z (E (E (F Qa))) mz
lemma mB:V BE FD 10:=Z (G (G (E Qa))) kv
lemma mC:V HS FD 11:=d7 (a9 (O (O (G (G PN)))) (G (H (F PQ)))) (I mB a4) (F (H Qu))
lemma mD:V HW tr 10:=Z (H (G (E Qa))) dv
lemma mE:V HX tn 10:=d7 (a9 (N (O (G (G PN)))) (H (H (F PQ)))) (I lx a4) (E (H Qu))
lemma mF:V uU s8 6:=d7 (a9 (G (E (G PM))) (F (H (F PQ)))) (I (b7 4093 dU) a4) (G (F Qu))
lemma mG:V Ia tn 6:=Z (F (G (E Qa))) mF
lemma mH:V C4 tn 10:=d7 (a9 (H (E (F PM))) (E (H (F PQ)))) (I lE (I lC (I hZ (I ev (I mG a4))))) (H (F Qu))
lemma mI:V tP tn 8:=Z (E (G (E Qa))) eW
lemma mJ:V tU tn 9:=d7 (a9 (E (H (G PM))) (G (F (F PQ)))) (I mI a4) (F (F Qu))
lemma mK:V Ie tn 9:=Z (G (H (E Qa))) mJ
lemma mL:V uU uR 8:=d7 (a9 (G (E (G PM))) (F (E (G PO)))) (I (b7 4092 dU) a4) (E (F Qu))
lemma mM:V uU zN 8:=d7 (a9 (G (E (G PM))) (H (F (F PQ)))) (I (b5 (H (H (E Qa))) dx) a4) (G (E Qu))
lemma mN:V uU DY 8:=d7 (a9 (G (E (G PM))) (H (F (F PQ)))) (I (b5 (F (H (F PY))) dy) a4) (H (E Qu))
lemma mO:V uX Bo 8:=Z (F (H (E Qa))) mN
lemma mP:V Ig s8 6:=Z (E (H (E Qa))) dx
lemma mQ:V Ii s8 6:=Z (G (F (E Qa))) dx
lemma mR:V Ij GF 6:=Z (H (F (E Qa))) dx
lemma mS:V Ik s8 7:=Z (F (F (E Qa))) gx
lemma mT:V Ij a3 5:=Z (E (F (E Qa))) dU
lemma mU:V DC a3 5:=Z (G (E (E Qa))) dU
lemma mV:V Il s8 9:=j8 (c7 b3 (H (E (E Qa))) (c0 (a9 (N (G (G PN))) (F (F (F PQ)))) (I mL a4) (F (E Qu))) (c7 b9 (G (G (H PX))) (c0 (a9 (N (G (G PN))) (F (F (F PQ)))) (I mM a4) (E (E Qu))) (c7 cV (H (H (H PX))) (c0 (a9 (N (G (G PN))) (E (F (F PQ)))) (I mO a4) (G (G Qv))) (c7 cW (E (H (H PX))) (c0 (a9 (N (G (G PN))) (G (E (F PQ)))) (I (b5 (F (G (F PW))) mP) (I (b5 (F (G (F PW))) mQ) (I (b5 (F (E (E Qa))) mR) a4))) (H (G Qv))) (c0 (a9 (N (G (G PN))) (H (E (F PQ)))) (I mS (I mP (I mQ (I mF (I (b7 4093 dU) (I (b7 4093 mT) (I (b7 4093 mU) a4))))))) (F (G Qv)))))))
lemma mW:V Is tn 9:=Z (E (E (E Qa))) mV
lemma mX:V It tn 9:=Z (G (G (G Qb))) mV
lemma mY:V tC s8 9:=Z (H (G (G Qb))) ik
lemma mZ:V vG s8 10:=d7 (a9 (F (E (G PM))) (F (E (F PQ)))) (I mY a4) (E (G Qv))
lemma nd:V Iv tn 10:=Z (F (G (G Qb))) mZ
lemma nf:V Ix tn 10:=d7 (a9 (O (O (H (G PN)))) (E (E (F PQ)))) (I mW a4) (G (H Qv))
lemma ng:V IB tn 10:=d7 (a9 (N (O (H (G PN)))) (G (G (E PQ)))) (I lE a4) (H (H Qv))
lemma nh:V IF tn 9:=Z (E (G (G Qb))) mV
lemma ni:V IG tn 10:=d7 (a9 (N (H (G PN))) (H (G (E PQ)))) (I nh (I ed a4)) (F (H Qv))
lemma nj:V IK tn 10:=Z (G (H (G Qb))) ni
lemma nl:V IM tn 9:=Z (H (H (G Qb))) lE
lemma nm:V vB tn 9:=Z (F (H (G Qb))) ed
lemma nn:V IP tn 8:=Z (E (H (G Qb))) eW
lemma no:V td tc 7:=d7 (a9 (H (G (G PM))) (E (H (H PO)))) (I dk a4) (E (H Qv))
lemma np:V yG tn 7:=Z (G (F (G Qb))) no
lemma nq:V IQ tn 8:=d7 (a9 (O (O (F (G PN)))) (F (G (E PQ)))) (I np a4) (G (F Qv))
lemma nr:V IV tn 8:=Z (H (F (G Qb))) nq
lemma nt:V IW tn 7:=Z (F (F (G Qb))) gx
lemma nv:V IX tn 8:=d7 (a9 (N (O (F (G PN)))) (E (G (E PQ)))) (I nt a4) (H (F Qv))
lemma nx:V Ja tn 8:=Z (E (F (G Qb))) nv
lemma ny:V Jb tn 12:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (N (F (G PN))) (G (H (E PQ)))) (I (b5 (G (G (E PV))) mE) a4) (F (F Qv))) (c7 b9 (E (F (H PV))) (c0 (a9 (N (F (G PN))) (G (H (E PQ)))) (I (b5 (G (E (G Qb))) mE) a4) (E (F Qv))) (c7 cU (H (F (F PX))) (c0 (a9 (N (F (G PN))) (G (H (E PQ)))) (I (b5 (G (G (H Qa))) mE) a4) (G (E Qv))) (c7 cV (G (E (H PV))) (c0 (a9 (N (F (G PN))) (G (H (E PQ)))) (I (b5 (H (E (G Qb))) mE) a4) (H (E Qv))) (c7 cW (H (E (H PV))) (c0 (a9 (N (F (G PN))) (H (H (E PQ)))) (I (b5 (F (E (G Qb))) mH) (I (b5 (F (E (G Qb))) mJ) (I (b5 (F (E (G Qb))) mK) (I (b5 (F (E (G Qb))) mW) (I (b5 (F (E (G Qb))) mX) a4))))) (F (E Qv))) (c7 cX (F (F (F PX))) (c0 (a9 (N (F (G PN))) (F (H (E PQ)))) (I (b5 (E (H (G PV))) nd) (I (b5 (E (H (G PV))) nf) (I (b5 (E (H (G PV))) ng) (I (b5 (E (H (G PV))) nj) (I (b5 (E (H (G PV))) mH) (I (b5 (E (H (G PV))) lx) (I (b5 (E (H (G PV))) mJ) a4))))))) (E (E Qv))) (c0 (a9 (N (F (G PN))) (E (H (E PQ)))) (I lE (I nl (I mW (I mX (I nm (I mI (I nn (I nr (I nx a4))))))))) (O (G Qw)))))))))
lemma nz:V HX s8 10:=d7 (a9 (N (O (G (G PN)))) (G (F (E PQ)))) (I gA a4) (N (G Qw))
lemma nA:V vG tn 10:=d7 (a9 (F (E (G PM))) (H (F (E PQ)))) (I nm a4) (O (O (H Qw)))
lemma nB:V Iv s8 10:=Z (E (E (G Qb))) nA
lemma nC:V Jb s8 11:=d7 (a9 (N (F (G PN))) (F (F (E PQ)))) (I nz (I nB a4)) (N (O (H Qw)))
lemma nD:V HX vO 10:=d7 (a9 (N (O (G (G PN)))) (H (H (F PQ)))) (I lM a4) (N (H Qw))
lemma nE:V IB vO 10:=d7 (a9 (N (O (H (G PN)))) (G (G (E PQ)))) (I ln a4) (O (O (F Qw)))
lemma nF:V Jb vO 11:=d7 (a9 (N (F (G PN))) (E (F (E PQ)))) (I nD (I nE a4)) (N (O (F Qw)))
lemma nG:V HX DD 10:=d7 (a9 (N (O (G (G PN)))) (H (H (F PQ)))) (I lF a4) (N (F Qw))
lemma nH:V Is DD 9:=Z (G (G (H Qb))) mV
lemma nI:V Ix DD 10:=d7 (a9 (O (O (H (G PN)))) (E (E (F PQ)))) (I nH a4) (O (O (E Qw)))
lemma nJ:V Jb DD 11:=d7 (a9 (N (F (G PN))) (G (E (E PQ)))) (I nG (I nI a4)) (N (O (E Qw)))
lemma nK:V Dt GF 8:=Z (H (G (H Qb))) eW
lemma nL:V AN a3 8:=d7 (a9 (E (G (F PM))) (H (E (E PQ)))) (I fh (I fp (I jL (I iP a4)))) (N (E Qw))
lemma nM:V AT a3 8:=Z (F (G (H Qb))) nL
lemma nN:V Ig a3 5:=Z (E (G (H Qb))) dU
lemma nO:V tT a3 5:=Z (G (H (H Qb))) dU
lemma nP:V HX GF 10:=d7 (a9 (N (O (G (G PN)))) (F (E (E PQ)))) (I nK (I (b7 4031 nM) (I (b7 4031 nN) (I (b7 4031 nO) a4)))) (G (G Qx))
lemma nQ:V Jb GF 11:=d7 (a9 (N (F (G PN))) (E (E (E PQ)))) (I nP a4) (H (G Qx))
lemma nR:V DF tc 9:=Z (H (H (H Qb))) ln
lemma nS:V Il tc 9:=Z (F (H (H Qb))) mV
lemma nT:V HX tc 10:=d7 (a9 (N (O (G (G PN)))) (G (G (G PS)))) (I nR (I nS a4)) (F (G Qx))
lemma nU:V Jb tc 11:=d7 (a9 (N (F (G PN))) (E (E (E PQ)))) (I nT a4) (E (G Qx))
lemma nV:V Gn wV 9:=Z (E (H (H Qb))) lA
lemma nW:V C4 wV 10:=d7 (a9 (H (E (F PM))) (H (G (G PS)))) (I nV a4) (G (H Qx))
lemma nX:V vs wV 9:=Z (G (F (H Qb))) ed
lemma nY:V IG wV 10:=d7 (a9 (N (H (G PN))) (F (G (G PS)))) (I nX a4) (H (H Qx))
lemma nZ:V IK wV 10:=Z (H (F (H Qb))) nY
lemma n5:V Jb wV 11:=d7 (a9 (N (F (G PN))) (E (G (G PS)))) (I nW (I nZ a4)) (F (H Qx))
lemma oa:V HX tQ 10:=d7 (a9 (N (O (G (G PN)))) (G (H (G PS)))) (I lT (I dF a4)) (E (H Qx))
lemma ob:V Jb tQ 11:=d7 (a9 (N (F (G PN))) (E (E (E PQ)))) (I oa a4) (G (F Qx))
lemma oc:V tC wV 9:=Z (F (F (H Qb))) ik
lemma od:V vG wV 10:=d7 (a9 (F (E (G PM))) (H (H (G PS)))) (I ja (I oc a4)) (H (F Qx))
lemma oe:V Iv uO 10:=Z (E (F (H Qb))) od
lemma og:V Jb uO 11:=d7 (a9 (N (F (G PN))) (F (H (G PS)))) (I oe a4) (F (F Qx))
lemma oh:V Jz GF 10:=d7 (a9 (G (E (G PN))) (E (H (G PS)))) (I lH a4) (E (F Qx))
lemma oi:V HF tn 9:=Z (G (E (H Qb))) ik
lemma oj:V Jz tn 10:=d7 (a9 (G (E (G PN))) (G (F (G PS)))) (I lx (I oi a4)) (G (E Qx))
lemma ol:V IM tc 9:=Z (H (E (H Qb))) lE
lemma on:V Jz tc 10:=d7 (a9 (G (E (G PN))) (H (F (G PS)))) (I ol a4) (H (E Qx))
lemma oo:V IM s8 9:=Z (F (E (H Qb))) lA
lemma oq:V Jz s8 10:=d7 (a9 (G (E (G PN))) (F (F (G PS)))) (I oo (I lp a4)) (F (E Qx))
lemma os:V Jz wV 10:=d7 (a9 (G (E (G PN))) (E (H (G PS)))) (I ml a4) (E (E Qx))
lemma ot:V Jz vO 10:=Z (E (E (H Qb))) oq
lemma ou:V Jz tQ 10:=Z (G (G (F Qb))) on
lemma ov:V Jz DD 10:=Z (H (G (F Qb))) oj
lemma ow:V Jz uO 10:=Z (F (G (F Qb))) oh
lemma ox:V HF a3 8:=Z (E (G (F Qb))) fC
lemma oy:V JH a3 8:=Z (G (H (F Qb))) fC
lemma oz:V Av a3 5:=Z (H (H (F Qb))) dU
lemma oA:V JI a3 5:=Z (F (H (F Qb))) dU
lemma oB:V Jz a3 10:=j8 (c7 cW (E (H (F Qb))) (t5 [] oh) (c7 b3 (G (H (G PW))) (t5 [cW] oj) (c7 cX (H (H (G PW))) (t5 [b3,cW] on) (c7 b8 (F (H (G PW))) (t5 [cX,b3,cW] oq) (c7 cY (E (H (G PW))) (t5 [b8,cX,b3,cW] os) (c7 cU (F (F (G PW))) (t5 [cY,b8,cX,b3,cW] ot) (c7 dg (E (F (G PW))) (t5 [cU,cY,b8,cX,b3,cW] ou) (c7 cV (G (F (F Qb))) (t5 [dg,cU,cY,b8,cX,b3,cW] ov) (c7 dh (E (F (G PY))) (t5 [cV,dg,cU,cY,b8,cX,b3,cW] ow) (c0 (a9 (G (E (G PN))) (E (F (G PS)))) (I ox (I oy (I gQ (I lZ (I ez (I oz (I oA (I mT a4)))))))) (O (O (G Qy)))))))))))))
lemma oC:V JL a3 6:=Z (H (F (F Qb))) jL
lemma oD:V Il a3 7:=d7 (a9 (N (G (G PN))) (G (E (G PS)))) (I oC a4) (N (O (G Qy)))
lemma oE:V tP a3 6:=Z (F (F (F Qb))) eg
lemma oF:V tU a3 7:=d7 (a9 (E (H (G PM))) (H (E (G PS)))) (I oE a4) (N (G Qy))
lemma oG:V Jb a3 11:=j8 (c7 b3 (G (H (G PW))) (t5w [] (by decide) ny) (c7 b8 (F (H (G PW))) (t5 [b3] nC) (c7 cU (F (F (G PW))) (t5 [b8,b3] nF) (c7 cV (G (F (F Qb))) (t5 [cU,b8,b3] nJ) (c7 cW (E (H (F Qb))) (t5 [cV,cU,b8,b3] nQ) (c7 cX (H (H (G PW))) (t5 [cW,cV,cU,b8,b3] nU) (c7 cY (E (H (G PW))) (t5 [cX,cW,cV,cU,b8,b3] n5) (c7 dg (E (F (G PW))) (t5 [cY,cX,cW,cV,cU,b8,b3] ob) (c7 dh (E (F (G PY))) (t5 [dg,cY,cX,cW,cV,cU,b8,b3] og) (c0 (a9 (N (F (G PN))) (F (E (G PS)))) (I oB (I nM (I eQ (I oD (I oF a4))))) (G (H Qy))))))))))))
lemma oH:V zD tn 9:=Z (E (F (F Qb))) dM
lemma oI:V JP tn 8:=Z (G (E (F Qb))) nq
lemma oJ:V JQ tn 8:=Z (H (E (F Qb))) nq
lemma oK:V JR tn 8:=Z (F (E (F Qb))) jh
lemma oL:V JS tn 10:=d7 (a9 (H (E (G PN))) (E (E (G PS)))) (I oH (I lC (I oI (I oJ (I jf (I oK a4)))))) (H (H Qy))
lemma oM:V JW tn 9:=Z (E (E (F Qb))) gy
lemma oN:V JY GF 8:=Z (G (G (E Qb))) dB
lemma oO:V zS ty 8:=Z (H (G (E Qb))) dl
lemma oP:V tY te 8:=d7 (a9 (G (F (G PM))) (G (G (H PS)))) (I (b5 (H (G (G PV))) dy) (I (b5 (H (G (G PV))) dk) a4)) (F (H Qy))
lemma oQ:V J1 ty 8:=Z (F (G (E Qb))) oP
lemma oR:V y4 tn 9:=Z (E (G (E Qb))) dM
lemma oS:V uU tc 7:=d7 (a9 (G (E (G PM))) (H (G (H PS)))) (I dy a4) (E (H Qy))
lemma oT:V J3 tc 8:=d7 (a9 (F (E (G PN))) (F (G (H PS)))) (I oS a4) (G (F Qy))
lemma oU:V J6 tn 8:=Z (G (H (E Qb))) oT
lemma oV:V J7 tn 8:=d7 (a9 (E (E (G PN))) (E (G (H PS)))) (I eo a4) (H (F Qy))
lemma oW:V Kb tn 8:=Z (H (H (E Qb))) oV
lemma oX:V Kc tn 12:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (O (O (G (H PN)))) (G (H (H PS)))) (I (b5 (G (G (E PV))) jd) a4) (F (F Qy))) (c7 b9 (E (F (H PV))) (c0 (a9 (O (O (G (H PN)))) (G (H (H PS)))) (I (b5 (G (E (G Qb))) jd) a4) (E (F Qy))) (c7 cU (H (F (F PX))) (c0 (a9 (O (O (G (H PN)))) (G (H (H PS)))) (I (b5 (G (G (H Qa))) jd) a4) (G (E Qy))) (c7 cV (G (E (H PV))) (c0 (a9 (O (O (G (H PN)))) (G (H (H PS)))) (I (b5 (H (E (G Qb))) jd) a4) (H (E Qy))) (c7 cW (H (E (H PV))) (c0 (a9 (O (O (G (H PN)))) (H (H (H PS)))) (I (b5 (F (E (G Qb))) oL) (I (b5 (F (E (G Qb))) oM) (I (b5 (F (E (G Qb))) nm) (I jZ (I (b5 (F (H (E Qb))) oN) a4))))) (F (E Qy))) (c7 cX (F (F (F PX))) (c0 (a9 (O (O (G (H PN)))) (F (H (H PS)))) (I (b5 (E (H (G PV))) oi) (I (b5 (E (H (G PV))) ed) (I (b5 (E (H (G PV))) nm) (I oO (I oQ a4))))) (E (E Qy))) (c0 (a9 (O (O (G (H PN)))) (E (H (H PS)))) (I oM (I oH (I oR (I ed (I nm (I nn (I oI (I oJ (I oU (I oW a4)))))))))) (G (G Qz)))))))))
lemma oY:V Km tn 10:=d7 (a9 (N (O (G (H PN)))) (G (F (H PS)))) (I oi a4) (H (G Qz))
lemma oZ:V Kq GF 10:=Z (E (H (E Qb))) oY
lemma pa:V Ks GF 8:=Z (G (F (E Qb))) dB
lemma pb:V Kt s8 7:=Z (H (F (E Qb))) gG
lemma pc:V Ku s8 8:=d7 (a9 (N (G (H PN))) (H (F (H PS)))) (I pb a4) (F (G Qz))
lemma pd:V Ky GF 8:=Z (F (F (E Qb))) pc
lemma pe:V Kz a3 8:=Z (E (F (E Qb))) nL
lemma pf:V uU wV 6:=d7 (a9 (G (E (G PM))) (F (H (F PQ)))) (I (b7 3839 dU) a4) (E (G Qz))
lemma pg:V KA GF 6:=Z (G (E (E Qb))) pf
lemma ph:V KB GF 10:=d7 (a9 (O (O (H (H PN)))) (F (F (H PS)))) (I pa (I pd (I (b7 4031 pe) (I pg a4)))) (G (H Qz))
lemma pk:V KG GF 10:=Z (H (E (E Qb))) ph
lemma pl:V Kc GF 11:=d7 (a9 (O (O (G (H PN)))) (E (F (H PS)))) (I oZ (I pk a4)) (H (H Qz))
lemma pm:V C8 s8 10:=Z (F (E (E Qb))) jd
lemma pn:V Kc s8 11:=d7 (a9 (O (O (G (H PN)))) (G (E (H PS)))) (I pm (I nB a4)) (F (H Qz))
lemma po:V JS tc 10:=d7 (a9 (H (E (G PN))) (H (E (H PS)))) (I iD a4) (E (H Qz))
lemma pp:V zI xQ 9:=Z (E (E (E Qb))) iC
lemma pt:V Km xQ 10:=d7 (a9 (N (O (G (H PN)))) (F (E (H PS)))) (I pp a4) (G (F Qz))
lemma pu:V Kq tc 10:=Z (G (G (G Qc))) pt
lemma pv:V Kc tc 11:=d7 (a9 (O (O (G (H PN)))) (E (E (H PS)))) (I po (I pu a4)) (H (F Qz))
lemma pw:V C8 vO 10:=d7 (a9 (F (E (F PM))) (G (G (F PS)))) (I lN a4) (F (F Qz))
lemma px:V zD vO 9:=Z (H (G (G Qc))) jR
lemma py:V KO vO 10:=d7 (a9 (N (O (H (H PN)))) (H (G (F PS)))) (I px a4) (E (F Qz))
lemma pA:V Kc vO 11:=d7 (a9 (O (O (G (H PN)))) (F (G (F PS)))) (I pw (I py a4)) (G (E Qz))
lemma pB:V GE wV 9:=Z (F (G (G Qc))) iC
lemma pC:V C8 wV 10:=d7 (a9 (F (E (F PM))) (E (G (F PS)))) (I pB (I nX a4)) (H (E Qz))
lemma pD:V Kc wV 11:=d7 (a9 (O (O (G (H PN)))) (G (H (F PS)))) (I pC a4) (F (E Qz))
lemma pE:V GE DD 9:=Z (E (G (G Qc))) dM
lemma pF:V C8 DD 10:=d7 (a9 (F (E (F PM))) (G (G (F PS)))) (I pE a4) (E (E Qz))
lemma pG:V KT tQ 10:=d7 (a9 (N (H (H PN))) (H (H (F PS)))) (I jM a4) (G QA)
lemma pH:V KW DD 10:=Z (G (H (G Qc))) pG
lemma pI:V Kc DD 11:=d7 (a9 (O (O (G (H PN)))) (F (H (F PS)))) (I pF (I pH a4)) (H QA)
lemma pJ:V C8 wG 10:=Z (H (H (G Qc))) pC
lemma pK:V Kc wG 11:=d7 (a9 (O (O (G (H PN)))) (G (H (F PS)))) (I pJ a4) (F QA)
lemma pL:V Kc uO 11:=d7 (a9 (O (O (G (H PN)))) (E (H (F PS)))) (I oe a4) (O (E QA))
lemma pM:V JW a3 8:=Z (F (H (G Qc))) nL
lemma pN:V HW a3 8:=Z (E (H (G Qc))) fC
lemma pO:V GE a3 8:=Z (G (F (G Qc))) iK
lemma pP:V vs a3 7:=d7 (a9 (H (E (G PM))) (G (F (F PS)))) (I nN a4) (N (E QA))
lemma pQ:V vB a3 7:=Z (H (F (G Qc))) pP
lemma pR:V J1 a3 6:=Z (F (F (G Qc))) fo
lemma pS:V Ba a3 6:=Z (E (F (G Qc))) fo
lemma pT:V Kc a3 11:=j8 (c7 b3 (G (H (G PW))) (t5w [] (by decide) oX) (c7 cW (E (H (F Qb))) (t5 [b3] pl) (c7 b8 (F (H (G PW))) (t5 [cW,b3] pn) (c7 cX (H (H (G PW))) (t5 [b8,cW,b3] pv) (c7 cU (F (F (G PW))) (t5 [cX,b8,cW,b3] pA) (c7 cY (E (H (G PW))) (t5 [cU,cX,b8,cW,b3] pD) (c7 cV (G (F (F Qb))) (t5 [cY,cU,cX,b8,cW,b3] pI) (c7 cZ (H (F (G PW))) (t5 [cV,cY,cU,cX,b8,cW,b3] pK) (c7 dh (E (F (G PY))) (t5 [cZ,cV,cY,cU,cX,b8,cW,b3] pL) (c0 (a9 (O (O (G (H PN)))) (H (F (F PS)))) (I pM (I ox (I pN (I iM (I pO (I pP (I pQ (I iV (I pR (I pS a4)))))))))) QB))))))))))
lemma pU:V AV K1 10:=Z (G (E (G Qc))) mx
lemma pV:V wq DN 10:=Z (H (E (G Qc))) mx
lemma pW:V HH Fy 8:=Z (F (E (G Qc))) jv
lemma pX:V F6 Fy 8:=Z (E (E (G Qc))) jx
lemma pY:V K2 wV 5:=Z (G (G (H Qc))) ex
lemma pZ:V wR FD 8:=d7 (a9 (F (H (H PM))) (F (F (F PS)))) (I (b5 (H (G (H Qc))) pY) a4) (G (G QC))
lemma p3:V As Fy 8:=Z (F (G (H Qc))) pZ
lemma p4:V Ax Fy 10:=d7 (a9 (E (E (H PM))) (E (F (F PS)))) (I pW (I ks (I pX (I p3 a4)))) (H (G QC))
lemma p5:V xO K5 10:=Z (E (G (H Qc))) p4
lemma p6:V K6 K1 8:=Z (G (H (H Qc))) ko
lemma p7:V tY Fz 8:=d7 (a9 (G (F (G PM))) (G (G (H PS)))) (I (b5 (F (H (G PZ))) dx) (I (b5 (H (H (H Qc))) dk) a4)) (F (G QC))
lemma p8:V K7 K1 8:=Z (F (H (H Qc))) p7
lemma p9:V AC Fz 8:=d7 (a9 (G (G (F PM))) (G (E (F PS)))) (I (b5 (F (H (G PZ))) eV) (I (b5 (F (H (G PZ))) kn) a4)) (E (G QC))
lemma qa:V K9 K1 8:=Z (E (H (H Qc))) p9
lemma qb:V Lb tc 7:=Z (G (F (H Qc))) ep
lemma qc:V Lc K1 10:=d7 (a9 (O (O (F (H PN)))) (H (E (F PS)))) (I p6 (I p8 (I qa (I (b5 (H (F (H Qc))) qb) a4)))) (G (H QC))
lemma qd:V Lh Fz 10:=Z (F (F (H Qc))) qc
lemma qe:V Li Fz 11:=d7 (a9 (N (O (F (H PN)))) (F (E (F PS)))) (I qd a4) (H (H QC))
lemma qf:V Lm Du 8:=Z (E (F (H Qc))) dl
lemma qg:V Ln Du 8:=Z (G (E (H Qc))) ke
lemma qh:V AF ty 8:=d7 (a9 (H (G (F PM))) (E (E (F PS)))) (I (b5 (E (H (G PV))) ew) a4) (F (H QC))
lemma qi:V Lo Du 8:=Z (H (E (H Qc))) qh
lemma qj:V Lp Du 8:=Z (F (E (H Qc))) fF
lemma qk:V Lq Du 10:=d7 (a9 (N (F (H PN))) (G (G (E PS)))) (I qf (I qg (I qi (I qj a4)))) (E (H QC))
lemma ql:V AT te 10:=Z (E (E (H Qc))) qk
lemma qm:V IM ty 10:=Z (G (G (F Qc))) jq
lemma qn:V IG tc 10:=d7 (a9 (N (H (G PN))) (H (G (E PS)))) (I nS a4) (G (F QC))
lemma qo:V Lw tc 8:=d7 (a9 (G (E (H PN))) (F (G (E PS)))) (I dG a4) (H (F QC))
lemma qp:V Lq a3 8:=Z (H (G (F Qc))) nL
lemma qq:V AR a3 8:=Z (F (G (F Qc))) nL
lemma qr:V LA tc 10:=d7 (a9 (H (E (H PN))) (E (G (E PS)))) (I nS (I qo (I (b7 3967 qp) (I (b7 3967 qq) a4)))) (F (F QC))
lemma qs:V LE tc 10:=Z (E (G (F Qc))) qr
lemma qt:V LF DD 6:=Z (G (H (F Qc))) dx
lemma qu:V LG LH 8:=d7 (a9 (F (E (H PN))) (G (H (E PS)))) (I (b5 (H (H (F Qc))) qt) a4) (E (F QC))
lemma qv:V LL LH 8:=Z (F (H (F Qc))) p9
lemma qw:V LN LH 8:=Z (E (H (F Qc))) p9
lemma qx:V uU Fz 8:=d7 (a9 (G (E (G PM))) (H (F (F PQ)))) (I (b5 (F (H (G PZ))) dx) a4) (G (E QC))
lemma qy:V LO LH 8:=Z (G (F (F Qc))) qx
lemma qz:V LQ LH 8:=Z (H (F (F Qc))) qx
lemma qA:V LR LH 10:=d7 (a9 (E (E (H PN))) (H (H (E PS)))) (I qu (I qv (I qw (I qy (I qz a4))))) (H (E QC))
lemma qB:V ER Du 8:=Z (F (F (F Qc))) jl
lemma qC:V FW Du 8:=Z (E (F (F Qc))) gi
lemma qD:V LV DD 8:=Z (G (E (F Qc))) eW
lemma qE:V ES Du 10:=d7 (a9 (G (H (E PM))) (F (H (E PS)))) (I jm (I qB (I qC (I (b5 (G (F (H PY))) qD) a4)))) (F (E QC))
lemma qF:V ES Fw 10:=Z (H (E (F Qc))) qE
lemma qG:V Ho Fw 11:=d7 (a9 (H (E (E PM))) (E (H (E PS)))) (I qF a4) (E (E QC))
lemma qH:V LZ He 11:=Z (F (E (F Qc))) qG
lemma qI:V L0 tj 8:=Z (E (E (F Qc))) fN
lemma qJ:V L1 tj 8:=Z (G (G (E Qc))) dt
lemma qK:V L2 DD 8:=Z (H (G (E Qc))) dB
lemma qL:V JY DD 8:=Z (F (G (E Qc))) eW
lemma qM:V tJ tj 10:=d7 (a9 (O (O (G (F PN)))) (G (F (E PS)))) (I qI (I qJ (I (b5 (E (G (E Qc))) qK) (I (b5 (E (G (E Qc))) qL) a4)))) (G QD)
lemma qN:V HK L6 10:=Z (G (H (E Qc))) qM
lemma qO:V L9 GF 8:=Z (H (H (E Qc))) eW
lemma qP:V Bg GF 10:=d7 (a9 (H (H (F PM))) (H (F (E PS)))) (I qO (I (b7 4031 qq) (I (b7 4031 nM) (I (b7 4031 pS) a4)))) (O (H QD))
lemma qQ:V Mb GF 10:=Z (F (H (E Qc))) qP
lemma qR:V Mc GF 11:=d7 (a9 (N (O (G (F PN)))) (F (F (E PS)))) (I qQ a4) (N (H QD))
lemma qS:V Mh DD 6:=Z (E (H (E Qc))) dx
lemma qT:V LG DD 7:=d7 (a9 (F (E (H PN))) (E (F (E PS)))) (I qS a4) (F QD)
lemma qU:V Mj DD 6:=Z (G (F (E Qc))) dx
lemma qV:V Ml DD 6:=Z (H (F (E Qc))) dx
lemma qW:V LR DD 9:=d7 (a9 (E (E (H PN))) (G (E (E PS)))) (I qT (I qU (I qV a4))) (O (E QD))
lemma qX:V LR GF 9:=Z (F (F (E Qc))) qW
lemma qY:V Mn GF 10:=d7 (a9 (N (G (F PN))) (H (E (E PS)))) (I qX a4) (N (E QD))
lemma qZ:V Mr GF 11:=d7 (a9 (O (O (H (F PN)))) (F (E (E PS)))) (I qY a4) QE
lemma q0:V Mv tn 10:=d7 (a9 (N (O (H (F PN)))) (E (E (E PS)))) (I ed a4) (G (G QF))
lemma q1:V Mv s8 10:=Z (E (F (E Qc))) q0
lemma q2:V Mz tn 10:=d7 (a9 (N (H (F PN))) (G (G (G PT)))) (I iC a4) (H (G QF))
lemma q3:V MD tn 9:=Z (G (E (E Qc))) gy
lemma ra:V MF tn 7:=Z (H (E (E Qc))) ep
lemma rb:V tT tn 6:=Z (F (E (E Qc))) dx
lemma rc:V MG tn 10:=d7 (a9 (O (O (F (F PN)))) (H (G (G PT)))) (I q3 (I er (I ra (I d0 (I rb a4))))) (F (G QF))
lemma rd:V ML tn 7:=Z (E (E (E Qc))) ep
lemma re:V MN tn 6:=Z (G (G (G Qd))) ea
lemma rf:V MO tn 6:=d7 (a9 (N (O (F (F PN)))) (F (G (G PT)))) (I ex a4) (E (G QF))
lemma rg:V MR tn 10:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (G (G (E PV))) iC) a4) (G (H QF))) (c7 b9 (E (F (H PV))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (G (E (G Qb))) iC) a4) (H (H QF))) (c7 cP (G (F (F PX))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (H (G (G Qd))) iC) a4) (F (H QF))) (c7 cX (F (F (F PX))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (E (H (G PV))) iC) a4) (E (H QF))) (c7 cY (G (G (E PX))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (G (H (G PV))) iC) a4) (G (F QF))) (c7 cZ (F (G (G Qd))) (c0 (a9 (N (F (F PN))) (E (G (G PT)))) (I (b5 (E (G (G Qd))) iC) a4) (H (F QF))) (c0 (a9 (N (F (F PN))) (G (H (G PT)))) (I iC (I rd (I ea (I re (I rf a4))))) (F (F QF)))))))))
lemma rh:V MU GF 9:=Z (G (H (G Qd))) dF
lemma ri:V MW GF 10:=d7 (a9 (G (E (F PN))) (H (H (G PT)))) (I rh a4) (E (F QF))
lemma rj:V M0 tn 9:=Z (H (H (G Qd))) jM
lemma rk:V EL tn 9:=Z (F (H (G Qd))) iC
lemma rl:V MW tn 10:=d7 (a9 (G (E (F PN))) (F (H (G PT)))) (I rj (I rk a4)) (G (E QF))
lemma rm:V EL tc 9:=Z (E (H (G Qd))) dM
lemma rn:V MW tc 10:=d7 (a9 (G (E (F PN))) (E (H (G PT)))) (I rm a4) (H (E QF))
lemma ro:V MW s8 10:=Z (G (F (G Qd))) rl
lemma rp:V MW wV 10:=d7 (a9 (G (E (F PN))) (G (F (G PT)))) (I mm a4) (F (E QF))
lemma rq:V Lq s8 9:=Z (H (F (G Qd))) jM
lemma rr:V MU DD 9:=Z (F (F (G Qd))) mJ
lemma rt:V EL a3 8:=Z (E (F (G Qd))) iK
lemma ru:V M6 xQ 8:=Z (G (E (G Qd))) iO
lemma rv:V Ln a3 7:=Z (H (E (G Qd))) eQ
lemma rx:V Na a3 7:=Z (F (E (G Qd))) eQ
lemma ry:V MW xQ 10:=j8 (c7 b3 (E (E (G Qd))) (c0 (a9 (G (E (F PN))) (H (F (G PT)))) (I (b5 (H (G (G Qd))) rj) a4) (E (E QF))) (c7 b8 (G (G (H Qd))) (c0 (a9 (G (E (F PN))) (F (F (G PT)))) (I (b5 (F (G (H PX))) rq) a4) (G (G QG))) (c7 cV (H (G (H Qd))) (c0 (a9 (G (E (F PN))) (H (H (G PT)))) (I (b5 (F (G (H Qd))) rr) a4) (H (G QG))) (c7 cW (E (G (H Qd))) (c0 (a9 (G (E (F PN))) (H (H (G PT)))) (I (b5 (G (H (H Qd))) rh) a4) (F (G QG))) (c7 cX (H (H (H Qd))) (c0 (a9 (G (E (F PN))) (E (H (G PT)))) (I (b5 (F (H (H Qd))) rm) a4) (E (G QG))) (c7 cY (E (H (H Qd))) (c0 (a9 (G (E (F PN))) (G (F (G PT)))) (I (b5 (G (F (H Qd))) mm) a4) (G (H QG))) (c0 (a9 (G (E (F PN))) (E (F (G PT)))) (I (b7 4087 rt) (I ru (I (b7 4087 rv) (I (b7 4087 rx) a4)))) (H (H QG)))))))))
lemma rz:V MW wG 10:=Z (H (F (H Qd))) rp
lemma rA:V EL DD 9:=Z (F (F (H Qd))) iS
lemma rB:V MW DD 10:=d7 (a9 (G (E (F PN))) (G (E (G PT)))) (I rr (I rA a4)) (F (H QG))
lemma rC:V MW tQ 10:=d7 (a9 (G (E (F PN))) (E (H (G PT)))) (I jS a4) (E (H QG))
lemma rD:V M0 a3 8:=Z (E (F (H Qd))) nL
lemma rE:V Nh a3 5:=Z (G (E (H Qd))) ey
lemma rF:V Ni a3 5:=Z (H (E (H Qd))) ey
lemma rG:V Nj a3 5:=Z (F (E (H Qd))) dU
lemma rH:V Mj a3 5:=Z (E (E (H Qd))) dU
lemma rI:V MW a3 10:=j8 (c7 cW (E (H (F Qb))) (t5 [] ri) (c7 b3 (G (H (G PW))) (t5 [cW] rl) (c7 cX (H (H (G PW))) (t5 [b3,cW] rn) (c7 b8 (F (H (G PW))) (t5 [cX,b3,cW] ro) (c7 cY (E (H (G PW))) (t5 [b8,cX,b3,cW] rp) (c7 cP (F (F (G PY))) (t5 [cY,b8,cX,b3,cW] ry) (c7 cZ (H (F (G PW))) (t5 [cP,cY,b8,cX,b3,cW] rz) (c7 cV (G (F (F Qb))) (t5 [cZ,cP,cY,b8,cX,b3,cW] rB) (c7 dg (E (F (G PW))) (t5 [cV,cZ,cP,cY,b8,cX,b3,cW] rC) (c0 (a9 (G (E (F PN))) (H (E (G PT)))) (I qp (I rD (I rt (I rv (I rx (I rE (I rF (I rG (I mT (I mU (I rH a4))))))))))) (G (F QG))))))))))))
lemma rJ:V Hn vn 8:=Z (G (G (F Qd))) dX
lemma rK:V LA a3 9:=d7 (a9 (H (E (H PN))) (F (E (G PT)))) (I qp (I qq a4)) (H (F QG))
lemma rL:V No tn 8:=d7 (a9 (H (E (F PN))) (E (E (G PT)))) (I er a4) (F (F QG))
lemma rM:V yW tn 6:=d7 (a9 (E (F (H PM))) (G (G (H PT)))) (I iB a4) (E (F QG))
lemma rN:V Ns vO 6:=Z (H (G (F Qd))) rM
lemma rO:V tU vO 8:=d7 (a9 (E (H (G PM))) (H (G (H PT)))) (I rN a4) (G (E QG))
lemma rP:V MU tn 8:=Z (F (G (F Qd))) rO
lemma rQ:V tY s8 7:=d7 (a9 (G (F (G PM))) (F (G (H PT)))) (I dj a4) (H (E QG))
lemma rR:V uA tn 7:=Z (E (G (F Qd))) rQ
lemma rS:V Nu tn 7:=Z (G (H (F Qd))) gq
lemma rT:V Nv tn 12:=j8 (c7 b8 (F (F (H PV))) (c0 (a9 (F (E (F PN))) (E (G (H PT)))) (I (b5 (E (G (H PV))) q1) a4) (F (E QG))) (c7 b9 (E (F (H PV))) (c0 (a9 (F (E (F PN))) (E (G (H PT)))) (I (b5 (G (E (G Qb))) q0) a4) (E (E QG))) (c7 cP (G (F (F PX))) (c0 (a9 (F (E (F PN))) (E (G (H PT)))) (I (b5 (H (G (G Qd))) q0) a4) (G QH)) (c7 cV (G (E (H PV))) (c0 (a9 (F (E (F PN))) (E (G (H PT)))) (I (b5 (H (E (G Qb))) q0) a4) (H QH)) (c7 cX (F (F (F PX))) (c0 (a9 (F (E (F PN))) (G (H (H PT)))) (I (b5 (E (H (G PV))) q0) (I (b5 (E (H (G PV))) q2) (I (b5 (E (H (G PV))) ni) (I (b5 (E (H (G PV))) rc) (I (b5 (E (E (F PX))) qr) (I (b5 (E (E (F PX))) qs) (I (b5 (E (H (G PV))) rg) (I (b7 3966 rI) a4)))))))) (F QH)) (c7 cW (H (E (H PV))) (c0 (a9 (F (E (F PN))) (H (H (H PT)))) (I (b5 (F (E (G Qb))) rg) (I (b5 (F (E (G Qb))) q3) (I (b5 (F (E (G Qb))) rj) (I (b5 (F (E (G Qb))) nh) (I rJ (I (b7 4030 rK) a4)))))) (E QH)) (c0 (a9 (F (E (F PN))) (F (H (H PT)))) (I rc (I rj (I iC (I rk (I nh (I ed (I rL (I rP (I (b7 4094 qp) (I rR (I rS a4))))))))))) QI)))))))
lemma rU:V Nv s8 12:=Z (H (H (F Qd))) rT
lemma rV:V Nv xQ 11:=d7 (a9 (F (E (F PN))) (E (H (H PT)))) (I (b7 4087 rI) a4) (G (G QJ))
lemma rW:V LA s8 10:=d7 (a9 (H (E (H PN))) (G (F (H PT)))) (I gz a4) (H (G QJ))
lemma rX:V LA DD 10:=Z (F (H (F Qd))) rW
lemma rY:V LE DD 10:=Z (E (H (F Qd))) rW
lemma rZ:V Nv DD 11:=d7 (a9 (F (E (F PN))) (H (F (H PT)))) (I rX (I rY a4)) (F (G QJ))
lemma r4:V NJ DD 9:=Z (G (F (F Qd))) ja
lemma sc:V LV GF 8:=Z (H (F (F Qd))) dB
lemma sd:V NK GF 6:=Z (F (F (F Qd))) dx
lemma se:V NL GF 6:=Z (E (F (F Qd))) dx
lemma sf:V vm GF 6:=Z (G (E (F Qd))) ea
lemma sg:V NM GF 10:=j8 (c7 b3 (H (E (F Qd))) (c0 (a9 (E (E (F PN))) (F (F (H PT)))) (I (b5 (F (H (E Qb))) rh) a4) (E (G QJ))) (c7 b8 (F (E (F Qd))) (c0 (a9 (E (E (F PN))) (F (F (H PT)))) (I (b5 (F (E (E Qa))) rh) a4) (G (H QJ))) (c7 cP (E (E (F Qd))) (c0 (a9 (E (E (F PN))) (F (F (H PT)))) (I (b5 (G (H (H Qd))) rh) a4) (H (H QJ))) (c7 cV (G (G (E Qd))) (c0 (a9 (E (E (F PN))) (E (F (H PT)))) (I (b5 (H (H (F Qc))) r4) a4) (F (H QJ))) (c7 cY (H (G (E Qd))) (c0 (a9 (E (E (F PN))) (F (F (H PT)))) (I (b5 (F (G (E Qd))) rh) a4) (E (H QJ))) (c7 cZ (E (G (E Qd))) (c0 (a9 (E (E (F PN))) (F (F (H PT)))) (I (b5 (G (H (E Qd))) rh) a4) (G (F QJ))) (c0 (a9 (E (E (F PN))) (G (E (H PT)))) (I sc (I mR (I sd (I se (I sf a4))))) (H (F QJ)))))))))
lemma sh:V Nv GF 11:=d7 (a9 (F (E (F PN))) (H (E (H PT)))) (I sg a4) (F (F QJ))
lemma si:V MR tc 10:=d7 (a9 (N (F (F PN))) (E (G (G PT)))) (I dM a4) (E (F QJ))
lemma sj:V Nv tc 11:=d7 (a9 (F (E (F PN))) (F (E (H PT)))) (I si (I qn a4)) (G (E QJ))
lemma sk:V Nv wV 11:=d7 (a9 (F (E (F PN))) (E (E (H PT)))) (I nY (I (b7 3839 rI) a4)) (H (E QJ))
lemma sl:V Nv wG 11:=Z (H (H (E Qd))) sk
lemma sn:V MD a3 8:=Z (F (H (E Qd))) nL
lemma so:V NV a3 7:=d7 (a9 (O (O (G (E PN)))) (G (G (F PT)))) (I eg a4) (F (E QJ))
lemma sp:V Nv a3 11:=j8 (c7 b3 (G (H (G PW))) (t5w [] (by decide) rT) (c7 b8 (F (H (G PW))) (t5w [b3] (by decide) rU) (c7 cP (F (F (G PY))) (t5 [b8,b3] rV) (c7 cV (G (F (F Qb))) (t5 [cP,b8,b3] rZ) (c7 cW (E (H (F Qb))) (t5 [cV,cP,b8,b3] sh) (c7 cX (H (H (G PW))) (t5 [cW,cV,cP,b8,b3] sj) (c7 cY (E (H (G PW))) (t5 [cX,cW,cV,cP,b8,b3] sk) (c7 cZ (H (F (G PW))) (t5 [cY,cX,cW,cV,cP,b8,b3] sl) (c0 (a9 (F (E (F PN))) (H (G (F PT)))) (I rI (I qq (I sn (I iK (I oD (I so (I pP a4))))))) (E (E QJ)))))))))))
lemma sq:V HW GF 9:=Z (E (H (E Qd))) ik
lemma sr:V tJ GF 9:=Z (G (F (E Qd))) ik
lemma ss:V Ob GF 10:=d7 (a9 (N (O (G (E PN)))) (F (G (F PT)))) (I sq (I sr a4)) (G (G QK))
lemma st:V vD s8 8:=Z (H (F (E Qd))) dB
lemma su:V uQ s8 6:=Z (F (F (E Qd))) ea
lemma sv:V Of s8 10:=j8 (c7 b3 (H (E (E Qa))) (c0 (a9 (N (G (E PN))) (E (G (F PT)))) (I (b5 (E (G (H PV))) ik) a4) (H (G QK))) (c7 b9 (G (G (H PX))) (c0 (a9 (N (G (E PN))) (E (G (F PT)))) (I (b5 (F (H (F PW))) ik) a4) (F (G QK))) (c7 cP (H (G (H PX))) (c0 (a9 (N (G (E PN))) (E (G (F PT)))) (I (b5 (F (G (H PX))) ik) a4) (E (G QK))) (c7 cX (G (F (H PX))) (c0 (a9 (N (G (E PN))) (E (G (F PT)))) (I (b5 (E (E (H PW))) ik) a4) (G (H QK))) (c7 cY (E (F (E Qd))) (c0 (a9 (N (G (E PN))) (G (H (F PT)))) (I (b5 (H (G (H Qc))) ja) a4) (H (H QK))) (c7 cZ (G (E (E Qd))) (c0 (a9 (N (G (E PN))) (E (G (F PT)))) (I (b5 (G (E (F PW))) ik) a4) (F (H QK))) (c0 (a9 (N (G (E PN))) (H (H (F PT)))) (I st (I ij (I gk (I gl (I su a4))))) (E (H QK)))))))))
lemma sw:V Ok GF 10:=Z (H (E (E Qd))) sv
lemma sx:V Ol GF 11:=d7 (a9 (O (O (H (E PN)))) (F (H (F PT)))) (I ss (I sw a4)) (G (F QK))
lemma sy:V Op GF 10:=Z (F (E (E Qd))) ph
lemma sA:V Oq GF 11:=d7 (a9 (N (O (H (E PN)))) (E (H (F PT)))) (I sy a4) (H (F QK))
lemma sB:V Ow tM 9:=d7 (a9 (N (H (E PN))) (G (F (F PT)))) (I lv a4) (F (F QK))
lemma sC:V Oz tM 10:=d7 (a9 (O (O (F (E PN)))) (H (F (F PT)))) (I iS (I sB a4)) (E (F QK))
lemma sD:V Ow s8 9:=d7 (a9 (N (H (E PN))) (F (F (F PT)))) (I st (I rQ (I jg (I gP a4)))) (G (E QK))
lemma sE:V Oz s8 10:=d7 (a9 (O (O (F (E PN)))) (E (F (F PT)))) (I ik (I sD a4)) (H (E QK))
lemma sF:V Of wV 10:=d7 (a9 (N (G (E PN))) (G (H (F PT)))) (I ja a4) (F (E QK))
lemma sG:V xV tM 7:=d7 (a9 (G (F (H PM))) (F (H (G PP)))) (I kn a4) (E (E QK))
lemma sH:V OF tM 8:=d7 (a9 (N (O (F (E PN)))) (G (E (F PT)))) (I sG a4) (O (O (G QL)))
lemma sI:V ML a3 6:=Z (E (E (E Qd))) fw
lemma sJ:V OI tM 11:=j8 (c7 b3 (G (G (G Qe))) (c0 (a9 (N (F (E PN))) (H (E (F PT)))) (I (b5 (F (F (E PX))) sC) a4) (N (O (G QL)))) (c7 b8 (H (G (G Qe))) (c0 (a9 (N (F (E PN))) (H (E (F PT)))) (I (b5 (F (H (F PW))) sE) a4) (N (G QL))) (c7 cP (F (G (G Qe))) (c0 (a9 (N (F (E PN))) (H (E (F PT)))) (I (b5 (E (G (G Qe))) sC) a4) (G (H QL))) (c7 cX (G (H (G Qe))) (c0 (a9 (N (F (E PN))) (F (E (F PT)))) (I (b5 (H (H (H Qc))) si) a4) (H (H QL))) (c7 cY (H (H (G Qe))) (c0 (a9 (N (F (E PN))) (E (E (F PT)))) (I (b5 (F (H (G Qe))) sF) a4) (F (H QL))) (c7 cZ (E (H (G Qe))) (c0 (a9 (N (F (E PN))) (H (E (F PT)))) (I (b5 (G (F (G Qe))) sC) a4) (E (H QL))) (c0 (a9 (N (F (E PN))) (G (G (E PT)))) (I eW (I lv (I sH (I (b7 4091 fw) (I (b7 4091 sI) a4))))) (O (O (F QL))))))))))
lemma sK:V AV zG 10:=Z (H (F (G Qe))) gp
lemma sL:V xO vn 10:=Z (F (F (G Qe))) gp
lemma sM:V OP DD 9:=Z (E (F (G Qe))) dF
lemma sN:V OQ GF 9:=Z (G (E (G Qe))) ed
lemma sO:V OQ wG 9:=Z (H (E (G Qe))) ed
lemma sP:V OR Fw 8:=Z (F (E (G Qe))) jl
lemma sQ:V OQ DD 9:=Z (E (E (G Qe))) ed
lemma sR:V OR DD 8:=Z (G (G (H Qe))) dB
lemma sS:V LL DD 7:=Z (H (G (H Qe))) gq
lemma sT:V LO DD 7:=Z (F (G (H Qe))) oS
lemma sU:V OU DD 7:=Z (E (G (H Qe))) oS
lemma sV:V OV DD 11:=j8 (c7 b3 (G (H (H Qe))) (c0 (a9 (G (E (E PN))) (H (G (E PT)))) (I (b5 (H (H (H Qe))) sM) a4) (N (O (F QL)))) (c7 b8 (F (H (H Qe))) (c0 (a9 (G (E (E PN))) (H (G (E PT)))) (I (b5 (E (H (H Qe))) sM) a4) (N (F QL))) (c7 cP (G (F (H Qe))) (c0 (a9 (G (E (E PN))) (F (G (E PT)))) (I (b5 (F (G (H Qd))) qW) a4) (G (E QL))) (c7 cU (H (F (H Qe))) (c0 (a9 (G (E (E PN))) (H (G (E PT)))) (I (b5 (F (G (H Qa))) sM) a4) (H (E QL))) (c7 cW (F (F (H Qe))) (c0 (a9 (G (E (E PN))) (E (G (E PT)))) (I (b5 (E (F (H Qe))) sN) (I qu (I qv (I qw (I (b5 (H (H (F Qc))) qK) (I qy a4)))))) (F (E QL))) (c7 cZ (G (E (H Qe))) (c0 (a9 (G (E (E PN))) (G (H (E PT)))) (I (b5 (H (H (H PZ))) sM) (I (b5 (H (H (H PZ))) qW) (I (b5 (H (E (H Qe))) sO) (I sP a4)))) (E (E QL))) (c0 (a9 (G (E (E PN))) (H (H (E PT)))) (I sM (I qW (I sQ (I sR (I qK (I sS (I sT (I sU a4)))))))) (G QM))))))))
lemma sW:V Pe GF 11:=Z (F (E (H Qe))) sV
lemma sX:V Pf DD 12:=d7 (a9 (H (E (E PN))) (F (H (E PT)))) (I sV a4) (H QM)
lemma sY:V Pi vO 12:=d7 (a9 (F (E (E PN))) (E (H (E PT)))) (I mb a4) (F QM)
lemma sZ:V vW tM 7:=Z (E (E (H Qe))) hU
lemma s3:V v5 tM 8:=d7 (a9 (G (G (H PM))) (G (F (E PT)))) (I sZ a4) (E QM)
lemma s4:V Pm tM 8:=Z (G (G (F Qe))) s3
lemma s5:V Pn a3 10:=Z (H (G (F Qe))) iX
lemma s6:V FB a3 7:=Z (F (G (F Qe))) eQ
lemma QN:U c9 tj 14 tj:=i1 h9 i2 (E (G (F Qe))) dv
lemma QO:U c9 tK 14 tK:=i1 h9 i2 (G (H (F Qe))) dw
abbrev QQ:=l6 c9 g4 Pr Po
abbrev QR:List g7:=[⟨0,Nat.sub Ps (f7 QQ),QQ⟩]
set_option maxHeartbeats 0 in
lemma QS:QR.all (w7 c9 g4 Pp Pq Bs 14)=true:=by decide +kernel
lemma QP:U c9 Po 14 Po:=x4 (a9 (E (E (E PN))) (H (F (E PT)))) (I (b5 (H (H (F Qe))) dQ) (I (b5 (H (H (F Qe))) ej) (I (b5 (H (H (F Qe))) et) (I (b5 (H (H (F Qe))) eu) (I (b7 2039 fl) (I (b5 (F (H (F Qe))) fm) (I (b7 2039 fv) (I (b7 2039 fC) a4)))))))) QS
lemma QT:U c9 zW 14 zW:=i1 h9 i2 (E (H (F Qe))) gh
lemma QU:U c9 At 14 At:=i1 h9 i2 (G (F (F Qe))) gp
lemma QV:U c9 Pt 14 Pt:=i1 h9 i2 (H (F (F Qe))) (b5 (F (F (F Qe))) gN)
abbrev QX:=l6 c9 g4 Pu uO
abbrev QY:List g7:=[⟨0,Nat.sub Pv (f7 QX),QX⟩]
set_option maxHeartbeats 0 in
lemma QZ:QY.all (w7 c9 g4 Pp Pq Kk 14)=true:=by decide +kernel
lemma QW:U c9 uO 14 uO:=x4 (a9 (E (E (E PN))) (F (F (E PT)))) (I ie (I (b7 2047 iY) (I jc (I dQ (I je (I jk (I ej (I iT (I (b7 2047 im) (I et a4)))))))))) QZ
lemma Q8:U c9 Du 14 Du:=i1 h9 i2 (E (F (F Qe))) jr
lemma Q9:U c9 DM 14 DM:=i1 h9 i2 (G (E (F Qe))) js
lemma Ra:U c9 DO 14 DO:=i1 h9 i2 (H (E (F Qe))) jA
lemma Rb:U c9 yQ 14 yQ:=i1 h9 i2 (F (E (F Qe))) jB
lemma Rc:U c9 DP 14 DP:=i1 h9 i2 (E (E (F Qe))) jC
lemma Rd:U c9 Ck 14 Ck:=i1 h9 i2 (G (G (E Qe))) jD
abbrev Rf:=l6 c9 g4 Pw tQ
abbrev Rg:List g7:=[⟨0,Nat.sub Px (f7 Rf),Rf⟩]
set_option maxHeartbeats 0 in
lemma Rh:Rg.all (w7 c9 g4 Pp Pq BJ 14)=true:=by decide +kernel
lemma Re:U c9 tQ 14 tQ:=x4 (a9 (E (E (E PN))) (E (F (E PT)))) (I hY (I jM (I jS (I (b7 3071 gB) (I (b7 3071 jT) (I j7 a4)))))) Rh
lemma Ri:U c9 Fw 14 Fw:=i1 h9 i2 (H (G (E Qe))) kl
lemma Rj:U c9 Fy 14 Fy:=i1 h9 i2 (F (G (E Qe))) kv
lemma Rk:U c9 FT 14 FT:=i1 h9 i2 (E (G (E Qe))) kB
lemma Rl:U c9 F2 14 F2:=i1 h9 i2 (G (H (E Qe))) kH
lemma Rm:U c9 zX 14 zX:=i1 h9 i2 (H (H (E Qe))) kI
lemma Rn:U c9 F5 14 F5:=i1 h9 i2 (F (H (E Qe))) kN
lemma Ro:U c9 wG 14 wG:=i1 h9 i2 (E (H (E Qe))) mq
lemma Rp:U c9 HG 14 HG:=i1 h9 i2 (G (F (E Qe))) mr
lemma Rq:U c9 HB 14 HB:=i1 h9 i2 (H (F (E Qe))) mx
lemma Rr:U c9 HL 14 HL:=i1 h9 i2 (F (F (E Qe))) my
lemma Rs:U c9 zM 14 zM:=i1 h9 i2 (E (F (E Qe))) mA
lemma Rt:U c9 FD 14 FD:=i1 h9 i2 (G (E (E Qe))) mC
lemma Ru:U c9 tr 14 tr:=i1 h9 i2 (H (E (E Qe))) mD
abbrev Rw:=l6 c9 g4 Py wV
abbrev Rx:List g7:=[⟨0,Nat.sub 19025 (f7 Rw),Rw⟩]
set_option maxHeartbeats 0 in
lemma Ry:Rx.all (w7 c9 g4 Pp Pq 16912 14)=true:=by decide +kernel
lemma Rv:U c9 wV 14 wV:=x4 (a9 (E (E (E PN))) (G (E (E PT)))) (I mo (I (b7 3839 oG) (I (b7 3839 pT) a4))) Ry
lemma Rz:U c9 K1 14 K1:=i1 h9 i2 (F (E (E Qe))) pU
lemma RA:U c9 DN 14 DN:=i1 h9 i2 (E (E (E Qe))) pV
lemma RB:U c9 K5 14 K5:=i1 h9 i2 (G (G Qf)) p5
lemma RC:U c9 Fz 14 Fz:=i1 h9 i2 (H (G Qf)) qe
lemma RD:U c9 te 14 te:=i1 h9 i2 (F (G Qf)) ql
lemma RE:U c9 ty 14 ty:=i1 h9 i2 (E (G Qf)) qm
abbrev RG:=l6 c9 g4 Pz tc
abbrev RH:List g7:=[⟨0,Nat.sub PA (f7 RG),RG⟩]
set_option maxHeartbeats 0 in
lemma RI:RH.all (w7 c9 g4 Pp Pq wv 14)=true:=by decide +kernel
lemma RF:U c9 tc 14 tc:=x4 (a9 (E (E (E PN))) (H (E (E PT)))) (I qn (I pu (I (b7 3967 md) (I (b7 3967 iY) (I qr (I qs (I iu a4))))))) RI
lemma RJ:U c9 LH 14 LH:=i1 h9 i2 (G (H Qf)) qA
lemma RK:U c9 He 14 He:=i1 h9 i2 (H (H Qf)) qH
lemma RL:U c9 L6 14 L6:=i1 h9 i2 (F (H Qf)) qN
abbrev RN:=l6 c9 g4 PC PB
abbrev RO:List g7:=[⟨0,Nat.sub PD (f7 RN),RN⟩]
abbrev RQ:=RO.flatMap (fun s=>u9 c9 Pq wv 13 (true,s))
abbrev RR:=Fu c9 g4 Pp Pq wv 13
set_option maxHeartbeats 0 in
lemma RS:(RQ.take 1).all RR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma RT:(RQ.drop 1).all RR=true:=by decide +kernel
lemma RU:RQ.all RR=true:=Xz RS RT
set_option maxHeartbeats 0 in
lemma RP:RO.all (w7 c9 g4 Pp Pq wv 14)=true:=Eg c9 g4 Pp Pq wv 11 RO (by decide +kernel) RU
lemma RM:U c9 PB 14 PB:=x4 (a9 (E (E (E PN))) (F (E (E PT)))) (I (b5 (E (H Qf)) qR) (I (b5 (E (H Qf)) qZ) (I (b7 4027 sp) (I (b7 4027 oG) (I (b5 (E (H Qf)) sx) (I (b5 (E (H Qf)) sA) (I (b5 (G (F Qf)) sJ) a4))))))) RP
lemma RV:U c9 zG 14 zG:=i1 h9 i2 (H (F Qf)) sK
lemma RW:U c9 vn 14 vn:=i1 h9 i2 (F (F Qf)) sL
lemma RX:U c9 GF 14 GF:=i1 h9 i2 (E (F Qf)) sW
lemma RY:U c9 DD 14 DD:=i1 h9 i2 (G (E Qf)) sX
lemma RZ:U c9 vO 14 vO:=i1 h9 i2 (H (E Qf)) sY
abbrev R1:=l6 c9 g4 PE xQ
abbrev R2:List g7:=[⟨0,Nat.sub PF (f7 R1),R1⟩]
abbrev R4:=R2.flatMap (fun s=>u9 c9 Pq Kk 13 (true,s))
abbrev R5:=Fu c9 g4 Pp Pq Kk 13
set_option maxHeartbeats 0 in
lemma R6:(R4.take 4).all R5=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma R7:((R4.drop 4).take 1).all R5=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma R8:((R4.drop 5).take 7).all R5=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma R9:((R4.drop 12).take 2).all R5=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sa:(R4.drop 14).all R5=true:=by decide +kernel
lemma Sb:R4.all R5=true:=Xz R6 (y6 R7 (y6 R8 (y6 R9 Sa)))
set_option maxHeartbeats 0 in
lemma R3:R2.all (w7 c9 g4 Pp Pq Kk 14)=true:=Eg c9 g4 Pp Pq Kk 11 R2 (by decide +kernel) Sb
lemma R0:U c9 xQ 14 xQ:=x4 (a9 (E (E (E PN))) (E (E (E PT)))) (I (b7 4087 rI) (I pp (I (b7 4087 gB) (I (b7 4087 fl) (I fm (I (b7 4087 fv) (I (b7 4087 mg) (I (b7 4087 rt) (I lO (I (b7 4087 iN) a4)))))))))) R3
abbrev Sd:=l6 c9 g4 PG tM
abbrev Se:List g7:=[⟨0,Nat.sub PI (f7 Sd),Sd⟩]
abbrev Sg:=Se.flatMap (fun s=>u9 c9 Pq PH 13 (true,s))
abbrev Sh:=Fu c9 g4 Pp Pq PH 13
set_option maxHeartbeats 0 in
lemma Si:(Sg.take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sj:((Sg.drop 1).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sk:((Sg.drop 2).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sl:((Sg.drop 3).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sm:((Sg.drop 4).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sn:((Sg.drop 5).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma So:((Sg.drop 6).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sq:((Sg.drop 7).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sr:((Sg.drop 8).take 2).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ss:((Sg.drop 10).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma St:((Sg.drop 11).take 2).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Su:((Sg.drop 13).take 4).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sv:((Sg.drop 17).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sw:((Sg.drop 18).take 2).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sx:((Sg.drop 20).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sy:((Sg.drop 21).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sz:((Sg.drop 22).take 3).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SA:((Sg.drop 25).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SB:((Sg.drop 26).take 4).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SC:((Sg.drop 30).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SD:((Sg.drop 31).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SE:((Sg.drop 32).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SF:((Sg.drop 33).take 2).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SG:((Sg.drop 35).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SH:((Sg.drop 36).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SI:((Sg.drop 37).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SJ:((Sg.drop 38).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SK:((Sg.drop 39).take 9).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SM:((Sg.drop 48).take 1).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SN:((Sg.drop 49).take 2).all Sh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SP:(Sg.drop 51).all Sh=true:=by decide +kernel
lemma SQ:Sg.all Sh=true:=Xz Si (y6 Sj (y6 Sk (y6 Sl (y6 Sm (y6 Sn (y6 So (y6 Sq (y6 Sr (y6 Ss (y6 St (y6 Su (y6 Sv (y6 Sw (y6 Sx (y6 Sy (y6 Sz (y6 SA (y6 SB (y6 SC (y6 SD (y6 SE (y6 SF (y6 SG (y6 SH (y6 SI (y6 SJ (y6 SK (y6 SM (y6 SN SP)))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma Sf:Se.all (w7 c9 g4 Pp Pq PH 14)=true:=Eg c9 g4 Pp Pq PH 11 Se (by decide +kernel) SQ
lemma Sc:U c9 tM 14 tM:=x4 (a9 (E (E (E PN))) (O PU)) (I (b7 4091 iX) (I eW (I lv (I sJ (I (b7 4091 fl) (I (b7 4091 fC) (I sH (I s3 (I s4 (I (b7 4091 nL) (I (b7 4091 qq) (I (b7 4091 nM) (I (b7 4091 sn) (I (b7 4091 pe) a4)))))))))))))) Sf
lemma SR:U c9 s8 14 s8:=i1 h9 i2 (F (E Qf)) gL
lemma SS:U c9 tn 14 tn:=i1 h9 i2 (E (E Qf)) gN
abbrev SW:=l6 c9 g4 PJ a3
abbrev SX:List g7:=[⟨0,Nat.sub PL (f7 SW),SW⟩]
abbrev SZ:=SX.flatMap (fun s=>u9 c9 Pq PK 13 (true,s))
abbrev S0:=Fu c9 g4 Pp Pq PK 13
set_option maxHeartbeats 0 in
lemma S1:(SZ.take 3).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S2:((SZ.drop 3).take 4).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S3:((SZ.drop 7).take 1).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S4:((SZ.drop 8).take 3).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S5:((SZ.drop 11).take 10).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S6:((SZ.drop 21).take 8).all S0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S7:(SZ.drop 29).all S0=true:=by decide +kernel
lemma S8:SZ.all S0=true:=Xz S1 (y6 S2 (y6 S3 (y6 S4 (y6 S5 (y6 S6 S7)))))
set_option maxHeartbeats 0 in
lemma SY:SX.all (w7 c9 g4 Pp Pq PK 14)=true:=Eg c9 g4 Pp Pq PK 11 SX (by decide +kernel) S8
lemma SV:U c9 a3 14 a3:=x4 (a9 (E (E (E PN))) (N PU)) (I s5 (I lc (I im (I gB (I jT (I lu (I sp (I oG (I pT (I iK (I fC (I fv (I eQ (I fh (I iN (I gQ (I s6 a4))))))))))))))))) SY
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 Pp Pq 0 0 14 []=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:(u7 Pq 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I QN (I QO (I QP (I QT (I QU (I QV (I QW (I Q8 (I Q9 (I Ra (I Rb (I Rc (I Rd (I Re (I Ri (I Rj (I Rk (I Rl (I Rm (I Rn (I Ro (I Rp (I Rq (I Rr (I Rs (I Rt (I Ru (I Rv (I Rz (I RA (I RB (I RC (I RD (I RE (I RF (I RJ (I RK (I RL (I RM (I RV (I RW (I RX (I RY (I RZ (I R0 (I Sc (I SR (I SS (I SV a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(3469223224:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (3469223224:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124725__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,1]⟩,⟨.or,[4,10]⟩,⟨.and,[5,6]⟩,⟨.or,[1,9]⟩,⟨.or,[0,8]⟩,⟨.not,[12]⟩,⟨.or,[13,16]⟩,⟨.and,[15,18]⟩,⟨.or,[3,16]⟩,⟨.or,[11,13]⟩,⟨.and,[20,21]⟩,⟨.and,[7,17]⟩,⟨.or,[14,22]⟩,⟨.or,[19,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124725__k15_aux
open PEqualNP.Outside.V_meta_124725__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124725__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
