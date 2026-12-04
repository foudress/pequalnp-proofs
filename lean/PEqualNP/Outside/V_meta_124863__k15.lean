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
namespace PEqualNP.Outside.V_meta_124863__k15_aux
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
def g4:ℕ:=8402758131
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
lemma cE:w8 (Fq.map (fun p=>(8402758131:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
abbrev cX:=0xfc0000000
abbrev cY:=0x41041041
abbrev cZ:=0x82082082
abbrev dg:=0x104104104
abbrev dh:=0x208208208
abbrev di:=0x410410410
abbrev dj:=0x820820820
abbrev dk:List (ℕ×ℕ):=[]
abbrev sr:=45771
abbrev ss:=B 4091
abbrev st:=0x3ffff
abbrev su:=0x15015015
abbrev sv:=B 4094
abbrev sw:=0x15015555
abbrev sx:=B 3070
abbrev sy:=0x14014151
abbrev sA:=0x1001404
abbrev sB:=0xffffffff
abbrev sC:=0x965025025
abbrev sD:=B 2046
abbrev sE:=0x9e7000027
abbrev sF:=0x8e08df7de81d8dc71a7997988107ce78c74a648706705704282701400
abbrev sG:=29127
abbrev sH:=16383
abbrev sI:=95703
abbrev sJ:=B 4030
abbrev sK:=0x7ffffff
abbrev sL:=0x9a6026026
abbrev sM:=0x8e07dd8da7d96518d068e68d80c7ca748687646444302181140
abbrev sN:=0x9c0027027
abbrev sO:=0x9e7027027
abbrev sP:=0x1e4026023
abbrev sQ:=0x803001004
abbrev sR:=0x7fffffffffffff
abbrev sS:=[(sC,9),(sE,9),(sL,9),(sN,9)]
abbrev sT:=0x84210
abbrev sU:=0x8c631
abbrev sV:=0x9e79e7027
abbrev sW:=0x1e4966023
abbrev sX:=0x803081004
abbrev sY:=0xfffffffffffffffffffff
abbrev sZ:=0x8c08e3023
abbrev s3:=B 2039
abbrev s4:=0x9809a6026
abbrev s5:=0x9c09c0027
abbrev s6:=0x9c09e7000
abbrev s7:=B 3966
abbrev s8:=0x9e7027
abbrev s9:=0x940965025
abbrev ta:=0x9c09e7027
abbrev tb:=0x1c0966023
abbrev tc:=0x800081004
abbrev td:=0xffffffffffff
abbrev te:=[(sZ,9),(s4,9),(s5,9),(s6,9),(s8,8),(s9,8)]
abbrev tf:=0x21084210
abbrev tg:=0x2528c631
abbrev th:=B 2043
abbrev ti:=B 2031
abbrev tj:=87381
abbrev tk:=B 3835
abbrev tm:=54093
abbrev tn:=0xfffff
abbrev tp:=0x8e3023000
abbrev tq:=B 2047
abbrev tr:=[(sE,9),(sL,9),(sC,8),(tp,7)]
abbrev ts:=0x9ca31
abbrev tu:=0x5c05d7017
abbrev tv:=B 3935
abbrev tw:=0x5d75d7017
abbrev tx:=0x1d4556013
abbrev ty:=0x403081004
abbrev tz:=B 3999
abbrev tA:=0x8e275c5d6450144
abbrev tB:=B 3807
abbrev tC:=0x19659
abbrev tD:=0x40e288204243102180
abbrev tE:=0x1c71c
abbrev tF:=0x1c110
abbrev tG:=0x1d75d
abbrev tH:=0x1c151
abbrev tI:=0x7ffffffff
abbrev tJ:=[(tm,7),(tC,7),(tE,6),(tj,6)]
abbrev tK:=0x94a31
abbrev tL:=0x71c7007
abbrev tM:=B 3839
abbrev tN:=0x6996946134d269064f4cd60a5094c8486344183302181
abbrev tO:=0x175d7017
abbrev tP:=0x14556013
abbrev tQ:=0x3081004
abbrev tR:=0x9e79e7000
abbrev tS:=B 4092
abbrev tT:=B 4090
abbrev tU:=B 3775
abbrev tV:=0x1c71c7
abbrev tW:=B 4086
abbrev tX:=91542
abbrev tY:=0x1c01c7
abbrev tZ:=0x540555
abbrev t4:=0x555015
abbrev t6:=0x596016
abbrev t7:=0x1c7007
abbrev uA:=0x580596
abbrev uB:=0x5d75d7
abbrev uC:=0x5561d3
abbrev uD:=0x81404
abbrev uE:=[(sG,6),(tX,6),(tY,6),(tZ,6),(t4,6),(t6,6),(tj,6),(t7,6),(uA,6)]
abbrev uF:=0x108421084210
abbrev uG:=0x139ce739ce73
abbrev uH:=B 4031
abbrev uI:=62415
abbrev uJ:=B 4027
abbrev uK:=0x8e3023023
abbrev uL:=B 2015
abbrev uM:=0x8e38c0023
abbrev uN:=0x965940025
abbrev uO:=B 4063
abbrev uQ:=0x15555015
abbrev uR:=0x14554011
abbrev uS:=0x1001004
abbrev uT:=0x965965000
abbrev uU:=B 3838
abbrev uV:=0x9a69a6000
abbrev uW:=0x8c0023023
abbrev uX:=B 2014
abbrev uY:=B 2011
abbrev uZ:=B 2007
abbrev vm:=B 1999
abbrev vn:=B 1951
abbrev vo:=B 1887
abbrev vp:=B 1759
abbrev vq:=[(tR,10),(ta,10),(uK,9),(uM,9),(uN,7),(uT,7),(sL,7),(uV,7),(uW,6)]
abbrev vr:=0x15a529494a31
abbrev vs:=0x9e79c0027
abbrev vt:=0x7de6584d25d150e4cd48c040
abbrev vu:=0xbefbc002f
abbrev vv:=0x1e4940023
abbrev vw:=0xa0b28000c
abbrev vx:=0x7ffffffffffffffffffffffff
abbrev vy:=0x3cf00f
abbrev vz:=0x55451355255040d50a4c9488346101
abbrev vA:=0xf3cf00f
abbrev vB:=0x414e003
abbrev vC:=0xb28100c
abbrev vD:=0xffffffffffffffff
abbrev vE:=0x65568f50d603302481
abbrev vF:=B 4089
abbrev vG:=B 3327
abbrev vH:=0x70071c7
abbrev vI:=B 4075
abbrev vJ:=0x68f649348603302181
abbrev vK:=0xd00d00d
abbrev vL:=0x400c001
abbrev vM:=0x900100c
abbrev vN:=0xd00d34d
abbrev vO:=0x400c141
abbrev vQ:=0x900120c
abbrev vR:=0xfffffffff
abbrev vS:=[(tm,7),(vK,7)]
abbrev vT:=0x38e00e
abbrev vU:=0x55451355040d50a4c9348101
abbrev vV:=0x38e38e
abbrev vW:=0x10e182
abbrev vX:=0x28020c
abbrev vY:=0xe00e38e
abbrev vZ:=0xf00f00f
abbrev v4:=0x38038e
abbrev v5:=B 3967
abbrev v6:=0x100182
abbrev v7:=0xb00b2c0
abbrev wc:=0xf00f3cf
abbrev wd:=0x400e1c3
abbrev we:=0xb00120c
abbrev wf:=0x7fffffffffffffff
abbrev wg:=[(uI,8),(vY,8),(tm,7),(vZ,7),(sr,6),(v7,6)]
abbrev wh:=0x27394a31
abbrev wi:=0xf3cf3cf
abbrev wj:=0x414e1c3
abbrev wk:=0xb28120c
abbrev wl:=[(vA,10),(wc,10)]
abbrev wm:=0xaebaebac0
abbrev wn:=0x8e18dd8da8578547d17ce78b7887435c24412c0
abbrev wo:=[(tm,7),(tC,7)]
abbrev wp:=0x3cf3c0
abbrev wq:=0x51338d2075435024c1480
abbrev wr:=0x3cf3cf
abbrev wt:=0x14e1c3
abbrev wu:=0x28120c
abbrev wv:=0xfffffffffffffff
abbrev ww:=[(vy,9),(wp,8),(tm,7)]
abbrev wx:=0xac0aebac0
abbrev wy:=B 3519
abbrev wz:=B 4078
abbrev wA:=0x17017017
abbrev wB:=0x71a69965861070f40e64d68c6896486074063441033023813c0
abbrev wC:=0x130134d3
abbrev wD:=0x65865070f64e40d34c30a6094081c63442831021c1040
abbrev wE:=0x15000555
abbrev wF:=0x16000596
abbrev wG:=0x170175d7
abbrev wH:=0x140161d3
abbrev wI:=0x3001404
abbrev wJ:=[(vH,8),(wA,8),(wC,7),(sG,6),(tX,6),(su,6),(tj,6),(wE,6),(wF,6)]
abbrev wK:=0x139ce739ca31
abbrev wL:=0xcc0cf3cc0
abbrev wM:=B 3455
abbrev wN:=0xaebac0
abbrev wO:=B 1535
abbrev wP:=0x5535525d15ce38d54b5482074c34824412c0
abbrev wQ:=B 3903
abbrev wR:=0xcf3cc0
abbrev wS:=B 1023
abbrev wT:=0x8e18df7de8577958d45d37d285184e38d7cb7c82077835c24412c0
abbrev wU:=B 4087
abbrev wV:=0x8e289f8de8dc89a7d97986977166534d25d16905ce58d48c34b64a5884464c44824412c0
abbrev wW:=0x640019659
abbrev wX:=0x40018051
abbrev wY:=0x600001608
abbrev wZ:=0xe40039e79
abbrev xA:=0x40038871
abbrev xB:=0xe00001608
abbrev xC:=0xe40e79e40
abbrev xD:=0x8d549178f58b8894065c5584543480
abbrev xE:=0x2cb00b
abbrev xF:=0x55355254e38d4c9488346243202201180
abbrev xG:=0x2cb2c0
abbrev xH:=[(uI,7),(wp,7),(tm,6),(xE,6),(xG,6),(t7,6)]
abbrev xI:=0x25294a31
abbrev xJ:=0xac0aeb000
abbrev xK:=0x8df85e8d78558d38528d18d084e38d7ca7895c85464c4483442340
abbrev xL:=0xac002bac0
abbrev xM:=0x8e18df85e8d18ce84b8487c37824412c0
abbrev xN:=0xb2cb00b
abbrev xO:=0x4a003
abbrev xP:=0xb281008
abbrev xQ:=0xe80e80e80
abbrev xR:=0xec0efbec0
abbrev xS:=B 1983
abbrev xT:=0xc0c7a8c0
abbrev xU:=0xe00281600
abbrev xV:=0xffffffffffffffffffffffff
abbrev xW:=B 1919
abbrev xX:=[(wL,9),(xC,9),(wx,9),(xJ,7),(xL,7),(xQ,7)]
abbrev xY:=0x2739c631
abbrev xZ:=0x175c0017
abbrev x3:=[(tL,9),(wA,8),(xZ,8)]
abbrev yA:=0x33cf3cc0
abbrev yB:=B 4093
abbrev yC:=0x75c75a5d65d445044e2c42821c1180
abbrev yD:=0x33033cc0
abbrev yE:=0x75c75971871175074f70e60d64c34b30a6496083873c64434022c1280
abbrev yF:=B 4077
abbrev yG:=0x8e30238c0
abbrev yH:=B 4061
abbrev yI:=0x8de8dd7996587d18cf7ce74d60c34b7897484466436024412c0
abbrev yJ:=0x130134c0
abbrev yK:=B 3071
abbrev yL:=0x4d30134c0
abbrev yM:=0xd00120c0
abbrev yN:=0x403001400
abbrev yO:=0xc71031c40
abbrev yP:=0x8df7dd79c75989844d34b30a2c7406
abbrev yQ:=0x71971871070f64e40d60c30a6094083873c63432821c0
abbrev yR:=0xcf3000cc0
abbrev yS:=0x7de8dd8996588d074d34c34b64a7c71c6
abbrev yT:=0xcc0033cc0
abbrev yU:=0x7de8918d08cf88e78b7ca7c97884434022c1280
abbrev yV:=0xc40031c40
abbrev yW:=0xcb2000c80
abbrev yX:=0x8e289d8dc7d98cf88e7cc70b74a7497086476462c32821c0
abbrev yY:=0xcf3033cc0
abbrev yZ:=0xf00328c0
abbrev y3:=0xc03001400
abbrev y4:=B 4029
abbrev y5:=[(yO,8),(yJ,7)]
abbrev zA:=[(yJ,7),(yR,7),(yG,7),(yT,7),(yV,6),(yW,6)]
abbrev zB:=0x27394a52
abbrev zC:=0xcf3cc0cc0
abbrev zD:=0x7de79c6587577d66534d25d15904cd48c8ca747446
abbrev zE:=0x19019019
abbrev zF:=0x1d01d01d
abbrev zG:=0x1401c011
abbrev zH:=0x39039e40
abbrev zI:=B 2045
abbrev zJ:=0xb00b00b
abbrev zK:=0xe79000e40
abbrev zL:=0x8e179d79c8db8d965889585379274f70d64c64b4ca649346283241180
abbrev zM:=0xeba000e80
abbrev zN:=0x8e17dd7dc8db8d88958537d274f70d64c64b4ca6493472832411c0
abbrev zO:=0xefbefbec0
abbrev zP:=0xf0c7a8c0
abbrev zQ:=0xe0b281600
abbrev zR:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev zS:=[(wm,11),(xR,11),(yA,10),(zC,10),(zH,9),(zK,8),(zM,8)]
abbrev zT:=0x421084210
abbrev zU:=0x529394a31
abbrev zV:=0x6db6db
abbrev zW:=0x59440e2882042431021c1180
abbrev zX:=0x75d75d
abbrev zY:=0x6db6c0
abbrev zZ:=0x5955934d259058e40d34a4895484c71c64c44833421c0
abbrev Ai:=0x1b6db
abbrev Aj:=0x40e2882042431021c1180
abbrev Ak:=0x6db01b
abbrev Al:=0x59359259058e38d5494c84874061c4243102201180
abbrev Am:=0x75d01d
abbrev An:=0x75d740
abbrev Ao:=0x7df7df
abbrev Ap:=0x55e1d3
abbrev Aq:=0x28160c
abbrev Ar:=0x7ffffffffffffffffffffff
abbrev As:=[(wr,10),(zV,10),(zX,10),(uB,10),(tG,9),(vy,9),(zY,9),(uI,8),(Ai,8),(wp,8),(Ak,8),(Am,8),(An,8)]
abbrev At:=0x10842108421084210
abbrev Au:=0x139ce739ca528c631
abbrev Av:=0x1f7df
abbrev Aw:=0x1e1d3
abbrev Ax:=0x3ffffffffffff
abbrev Ay:=[(tG,9),(uI,8),(Ai,8),(sI,7)]
abbrev Az:=0x94630
abbrev AA:=0x7df01f
abbrev AB:=0x7df7c0
abbrev AC:=0x71c71c
abbrev AD:=[(uB,10),(Av,10),(AA,10),(AB,10),(tG,9),(vy,9),(zY,9),(uI,8),(Ai,8),(Ak,8),(vV,8),(AC,8)]
abbrev AE:=0x842108421084210
abbrev AF:=0x9ce739ca528c631
abbrev AG:=0x175d75c0
abbrev AH:=0x71a59440e2882842021c1180
abbrev AI:=0x175c05d7
abbrev AJ:=0x6587166946534d259050e4cd48c707406204681380
abbrev AK:=0x134d34c0
abbrev AL:=0x6586565934d265070f64e58d34c30a6095881c64c44833421c0
abbrev AM:=0x71c01c7
abbrev AN:=0x65865451361268f64e60d50c4c93481c6483302181180
abbrev AO:=0x170175c0
abbrev AP:=0x175d75d7
abbrev AQ:=0x145561d3
abbrev AR:=0x3081404
abbrev AS:=B 4023
abbrev AT:=[(uB,10),(AI,9),(tL,7),(AK,7),(vH,7),(AM,7),(wC,7),(wA,7),(AO,7)]
abbrev AU:=0x139ce739ce30
abbrev AV:=0xf3c000f
abbrev AW:=[(tL,9),(vZ,8),(AV,8)]
abbrev AX:=0x1b6db6c0
abbrev AY:=0x71a65559468f40e50d60c30a6094872832421c1180
abbrev AZ:=0xb2cb2c0
abbrev A6:=0x2431c1180
abbrev A7:=0xf3cf3c0
abbrev Ba:=0x414e1c0
abbrev Bb:=0xb281200
abbrev Bc:=0x1b01b6db
abbrev Bd:=0x71a65868f40e34c30a6092881c63446431021c1040
abbrev Be:=0x1b6db01b
abbrev Bf:=0x1f7df7df
abbrev Bg:=0x1455e1d3
abbrev Bh:=0xb28160c
abbrev Bi:=0x3fffffffffffffffffffffffffffffffffffff
abbrev Bj:=[(Ao,12),(AP,11),(vA,10),(AX,10),(tG,9),(wc,9),(A7,9),(Bc,9),(Be,9),(AI,9)]
abbrev Bk:=0x2108421084210
abbrev Bl:=0x2739ce7394a30
abbrev Bm:=0xbefbef02f
abbrev Bn:=0x8e18e085f81e8dd8dc71a85785659481181040e7ca7897485c74462051442432821c1180
abbrev Bo:=0xaebaeb02b
abbrev Bp:=0x1f7df01f
abbrev Bq:=0x1455e013
abbrev Br:=0x2fbef02f
abbrev Bs:=0x75c5d6450144
abbrev Bt:=0xaeb02b02b
abbrev Bu:=B 2815
abbrev Bv:=0x1d01d740
abbrev Bw:=0x71a40e288284243202180
abbrev Bx:=0xd00034d
abbrev By:=0x1d01d75d
abbrev Bz:=0x1401c151
abbrev BA:=0x900160c
abbrev BB:=[(Bv,8),(sw,7),(tE,6),(Bx,6),(tm,6),(tj,6),(wE,6),(vK,6)]
abbrev BC:=0x8421084210
abbrev BD:=0x9ce739ce51
abbrev BE:=0xb6d02d02d
abbrev BF:=0x8e085e8dd8dc71a85185040e80a789748446205144243282180
abbrev BG:=0x8e38e3000
abbrev BH:=0xac0aeb02b
abbrev BJ:=0x2b02b02b
abbrev BK:=0x8e38c0000
abbrev BL:=0x78079e
abbrev BM:=0x500192
abbrev BN:=0x28060c
abbrev BO:=0x79e79e
abbrev BP:=0x51e192
abbrev BQ:=0xb80bae02e
abbrev BR:=0x1e496e023
abbrev BS:=0xa0b28100c
abbrev BT:=B 1791
abbrev BU:=[(Bt,10),(vs,10),(BE,10),(ta,10),(BG,9),(BH,9),(BJ,8),(BK,7),(BQ,8)]
abbrev BV:=0x14ad27394a52
abbrev BW:=B 3067
abbrev BX:=B 3063
abbrev BY:=B 3055
abbrev BZ:=0x5d75d7000
abbrev B6:=0x4d3013013
abbrev B7:=B 3039
abbrev B8:=0x4d34c0013
abbrev B9:=0x555540015
abbrev Ca:=0x555555000
abbrev Cb:=0x596016016
abbrev Cc:=0x596596000
abbrev Cd:=0x4c0013013
abbrev Ce:=B 3038
abbrev Cf:=B 3035
abbrev Cg:=B 3031
abbrev Ch:=B 3023
abbrev Ci:=B 2975
abbrev Cj:=B 2911
abbrev Ck:=B 2783
abbrev Cl:=[(BZ,10),(tu,10),(B6,9),(B8,9),(B9,7),(Ca,7),(Cb,7),(Cc,7),(Cd,6)]
abbrev Cm:=0x37037df7
abbrev Cn:=0x340369f3
abbrev Co:=0x7ffffffffffffffffff
abbrev Cp:=0xdb6036db6
abbrev Cq:=0x8e08df8de81d75c7d75d67914508ca8087c7786144
abbrev Cr:=B 3965
abbrev Cs:=B 3837
abbrev Ct:=0x8e08df8de81d75c75a7d75d65d479145044e8ca8087c77868058048c27c1780
abbrev Cu:=B 3069
abbrev Cv:=0x134c04d3
abbrev Cw:=0x15540555
abbrev Cx:=0x15555540
abbrev Cy:=0x16016596
abbrev Cz:=0x16596580
abbrev CA:=79059
abbrev CB:=B 3068
abbrev CC:=B 3065
abbrev CD:=B 3061
abbrev CE:=B 3053
abbrev CF:=B 3005
abbrev CG:=B 2941
abbrev CH:=B 2813
abbrev CI:=[(uB,10),(wC,9),(Cv,9),(AK,9),(Cw,7),(Cx,7),(Cy,7),(Cz,7),(CA,6)]
abbrev CJ:=0x15a529494a51
abbrev CK:=0x9e79c09e7
abbrev CL:=0x1e49409e3
abbrev CM:=0x803080004
abbrev CN:=0x37dc0df7
abbrev CO:=[(tO,10),(wG,10)]
abbrev CP:=0x71a59440e2042821c1180
abbrev CQ:=0x1b6db6db
abbrev CR:=0x71a59440e2882042431021c1180
abbrev CS:=0xbc0bef02f
abbrev CT:=0x1c096e023
abbrev CU:=0xa0028100c
abbrev CV:=0x71a40e204243282180
abbrev CW:=0x134c04c0
abbrev CX:=B 3007
abbrev CY:=B 2943
abbrev CZ:=B 2559
abbrev C0:=[(Bc,10),(AI,10),(By,10),(uB,10),(AK,9),(zV,9),(zF,8),(CW,7),(tO,8),(BO,8)]
abbrev C1:=0x294ad27394a52
abbrev C2:=B 3582
abbrev C3:=0x75d00001d
abbrev C4:=B 3551
abbrev C5:=0x78078001e
abbrev C6:=0x6db6c0000
abbrev C7:=0x89f85e89c79885665571288f84d7cc783701580
abbrev C8:=0x7df7c001f
abbrev Da:=0x1d4540013
abbrev Db:=0x60b28000c
abbrev Dc:=[(C3,9),(C5,9),(C6,8)]
abbrev Dd:=0xf7d000f7d
abbrev De:=B 3567
abbrev Df:=0xf80f80fbe
abbrev Dh:=B 3575
abbrev Di:=0x2cb2cb
abbrev Dj:=0x4a0c3
abbrev Dk:=0x281208
abbrev Dl:=0xa40029a69
abbrev Dm:=0xc40031c71
abbrev Dn:=0x8e28de8917908cf88e78d40b2ca4494082c73861c5283142101340
abbrev Do:=0x640019019
abbrev Dp:=[(Dl,8),(Dm,8),(tC,7),(Do,7)]
abbrev Dq:=0x5c5584543480
abbrev Dr:=B 3579
abbrev Ds:=0x19659640
abbrev Dt:=0x659659000
abbrev Du:=0xa69029a40
abbrev DA:=0x8e18dd8da85184e78b7887434422c0
abbrev DB:=0xe79e79e40
abbrev DC:=0x70c78840
abbrev DD:=0xe09201600
abbrev DE:=[(xC,10),(Ds,9),(Dt,9),(Du,9)]
abbrev DF:=0x94a51
abbrev DG:=0x1f7c07df
abbrev DH:=B 3581
abbrev DI:=0x88a8498087c7786
abbrev DJ:=0xfbe000fbe
abbrev DK:=[(wi,11),(AP,11)]
abbrev DL:=0x71a59440e2042432821c1180
abbrev DM:=[(uB,10),(wr,9),(zV,9),(zX,9),(BO,8)]
abbrev DN:=0x1084210
abbrev DO:=0x128c630
abbrev DP:=B 3583
abbrev DQ:=[(wr,9),(zV,9),(zX,9),(tG,8),(vy,8),(zY,8),(BO,8),(BL,7)]
abbrev DR:=0x9ca5294631
abbrev DS:=0x40e38d4ca5495885074861c4243282201180
abbrev DT:=0x4d34c0
abbrev DU:=[(wr,9),(zV,9),(zX,9),(BO,8),(BL,7),(tj,6),(t7,6),(DT,6)]
abbrev DV:=0xa529394631
abbrev DW:=B 4079
abbrev DX:=0x1d00075d
abbrev DY:=[(vN,7),(zF,7),(Bv,7),(DX,7),(tm,6),(tC,6),(tj,6)]
abbrev DZ:=0x4a528c631
abbrev EA:=0x70071c
abbrev EB:=0xd34000d
abbrev EC:=0x1d74075d
abbrev ED:=0x14540151
abbrev EE:=0x920060c
abbrev EF:=[(DX,7),(EA,5),(EB,5)]
abbrev EG:=[(Ao,11),(vA,9),(AX,9),(By,9),(EC,9)]
abbrev EH:=0x1294a50
abbrev EI:=[(wp,7),(AZ,7)]
abbrev EJ:=[(wr,9),(wc,8),(vA,8),(A7,8)]
abbrev EK:=0x8c630
abbrev EL:=0x134d34d3
abbrev EM:=[(uB,8),(wG,8),(tO,8),(AG,8),(EL,8),(vH,7),(AM,7)]
abbrev EN:=0x4a518c631
abbrev EO:=[(Ao,11),(wi,10),(CQ,10),(AP,10),(By,9),(wc,8)]
abbrev EP:=0x2728c630
abbrev EQ:=0x59355258e38d5482074c44833421c0
abbrev ER:=0x6c06db6c0
abbrev ES:=0xc045a0c0
abbrev ET:=0x600281600
abbrev EU:=0xe80ebae80
abbrev EV:=0x1f7c001f
abbrev EW:=0x14540013
abbrev EX:=0xb28000c
abbrev EY:=0xffffffffffffff
abbrev EZ:=[(xZ,8),(AV,8)]
abbrev E7:=0xec0ec0ec0
abbrev E8:=0x8a185f8de8dc89b85a7d97985d65d455348b4ca5495075862c42832421c1180
abbrev E9:=0x6c06db000
abbrev Fw:=0x8a189f89e89689589389288e38d84a7c97885865444c3482340
abbrev Fx:=0xec0efb000
abbrev Fy:=0xc0c7a000
abbrev Fz:=0xe00281000
abbrev FA:=0x3fffffffffffff
abbrev FB:=0xa40029a40
abbrev FC:=[(EU,9),(xC,9),(wx,9),(E7,9),(Fx,9)]
abbrev FD:=0x118c631
abbrev FE:=[(wx,9),(zY,8),(E9,8),(xQ,7),(xG,6),(FB,6)]
abbrev FG:=0x2949ca51
abbrev FH:=0xe40039e40
abbrev FI:=0xe40e79000
abbrev FJ:=0x8e189e7975d68d58d38925d148f88d8497875c6583441400
abbrev FK:=0xe79e40
abbrev FL:=0x5955d25915d05ce58d40a4495484872864434022c1280
abbrev FM:=0xa80aaaa80
abbrev FN:=B 3963
abbrev FO:=0xc80cb2c80
abbrev FP:=0xefbec0
abbrev FQ:=B 4083
abbrev FR:=B 4059
abbrev FT:=[(wL,10),(FH,9),(E9,9),(FI,9),(wN,9),(FK,9)]
abbrev FU:=0x25294a51
abbrev FV:=[(xC,10),(zY,9),(xJ,9),(FM,8)]
abbrev FW:=0x9ca51
abbrev FX:=[(zY,9),(xJ,9),(FO,8),(yT,8)]
abbrev FY:=0x9ce52
abbrev FZ:=[(xC,10),(wL,10),(FP,10),(E9,9),(xJ,9),(xL,8),(yT,8),(FM,8)]
abbrev F0:=0x9ce7294631
abbrev F1:=[(wx,10),(xC,10),(wL,10),(Fx,10),(zY,9)]
abbrev F2:=0x128c631
abbrev F3:=[(wx,10),(xC,10),(wL,10),(zY,9),(E9,9),(FK,8),(xL,8),(FI,8)]
abbrev F4:=0x39e79
abbrev F5:=0x45044e40d2c82871c5204243142101180
abbrev F6:=0xf3c03cf
abbrev F7:=0x41401c3
abbrev Ga:=0xb28020c
abbrev Gb:=[(AM,7),(AV,7)]
abbrev Gc:=0xe80e80eba
abbrev Gd:=0xec0efbefb
abbrev Gf:=0xc0c7a8f3
abbrev Gg:=0xe00281608
abbrev Gh:=0xffffffffffffffffffffffffffffffffffff
abbrev Gi:=[(xR,11),(zV,9),(BH,9),(wZ,8),(Gc,8)]
abbrev Gj:=0x139ca50
abbrev Gk:=0xf40f7df7d
abbrev Gl:=0x81f51338d2075c55845434c2081480
abbrev Gm:=[(zF,8),(vK,7),(DX,7),(su,6),(tm,6),(tC,6),(tj,6),(wE,6)]
abbrev Gn:=0x9ce739ca51
abbrev Go:=0x75d01d75d
abbrev Gp:=0x15401c151
abbrev Gq:=0x60900160c
abbrev Gr:=0x1d75d75d
abbrev Gs:=0x1455c151
abbrev Gu:=0x920160c
abbrev Gv:=0xb6d02db6d
abbrev Gw:=0xf7d03df7d
abbrev Gx:=0x17403c971
abbrev Gy:=0xe0900160c
abbrev Gz:=[(Go,11),(Gv,11)]
abbrev GA:=0xf4003df7d
abbrev GB:=0x81f5d65d55935524ce4cd4884875c55845434c2480
abbrev GE:=0x2d02d02d
abbrev GF:=0x25965
abbrev GG:=0x34d34
abbrev GH:=0x25000965
abbrev GI:=0x3d03df7d
abbrev GJ:=0x3403c971
abbrev GK:=[(By,10),(GE,8),(F4,7),(GF,6),(GG,6),(GH,6)]
abbrev GM:=0x294a4e50
abbrev GN:=[(GI,11),(GA,11)]
abbrev GO:=0x19019640
abbrev GP:=0xe79039e40
abbrev GQ:=0x70038840
abbrev GR:=0xe09001600
abbrev GS:=[(yO,7),(zK,7),(FB,6),(yV,6),(GO,6)]
abbrev GT:=0x1294a31
abbrev GU:=0xb6d000b6d
abbrev GV:=[(GA,11),(By,9),(BE,9),(GP,9),(GU,9)]
abbrev GW:=0x145401d3
abbrev GX:=0xb28060c
abbrev GY:=[(AI,10),(F6,9),(EV,9)]
abbrev GZ:=0x75d01d01d
abbrev G0:=0x71a40e88a849808786204243282180
abbrev G1:=[(By,10),(GZ,10)]
abbrev G2:=B 4062
abbrev Ha:=0xe38038e
abbrev Hb:=0x4100182
abbrev Hc:=0xa28020c
abbrev Hd:=0x659000659
abbrev He:=B 4047
abbrev Hf:=0x659019000
abbrev Hg:=0xe79039000
abbrev Hh:=0x70038000
abbrev Hi:=0xe09001000
abbrev Hj:=[(Du,8),(Hg,8),(yO,8)]
abbrev Hk:=0x659019019
abbrev Hl:=0xa69029000
abbrev Hm:=0xe79000e79
abbrev Hn:=0xc71000c71
abbrev Ho:=0xe79039e79
abbrev Hp:=0x70038871
abbrev Hq:=0xe09001608
abbrev Hr:=[(Hf,7),(Hl,7),(wZ,8),(Hm,8),(yO,7),(Dm,7),(Hn,7)]
abbrev Hs:=0x4e7394a73
abbrev Ht:=[(Gv,11),(Ho,11)]
abbrev Hu:=0xd34d00d
abbrev Hv:=0x1d75d01d
abbrev Hw:=0x1455c011
abbrev Hx:=0x920100c
abbrev Hy:=0xb6d02db40
abbrev Hz:=0x5d70175c0
abbrev HA:=0x1d40161c0
abbrev HB:=[(yL,7),(AO,7)]
abbrev HC:=0xd75035d40
abbrev HD:=0xf7d000f40
abbrev HE:=0x3d03d03d
abbrev HF:=0x3403c031
abbrev HG:=0x3d03df40
abbrev HH:=0xf7d03df40
abbrev HI:=0x17403c940
abbrev HJ:=[(GP,9),(Hy,8),(HC,8),(HD,8),(HG,8),(Bv,7)]
abbrev HK:=0x2518c630
abbrev HL:=0x2d02db6d
abbrev HM:=[(By,9),(HL,8),(HE,8),(HG,8)]
abbrev HN:=0xb4002db6d
abbrev HO:=0x5d70175d7
abbrev HP:=0x1d40161d3
abbrev HQ:=0x403001404
abbrev HR:=[(wG,8),(Hz,8)]
abbrev HS:=0xd75035d75
abbrev HT:=0xd75000d75
abbrev HU:=0xf0003cf3c
abbrev HV:=0xf3c000f3c
abbrev HW:=[(HH,10),(GI,10),(By,9),(BE,9),(GP,9),(HN,9),(HS,9),(HL,8),(Hy,8),(HT,8),(wZ,8),(HU,8),(HV,8)]
abbrev HX:=0x139ce739ca5294a31
abbrev HY:=[(vA,10),(tO,10)]
abbrev HZ:=0x3befbec0
abbrev Ia:=[(vA,10),(wr,10)]
abbrev Ib:=0xcb2032c80
abbrev Ic:=B 3951
abbrev Id:=0xc71000c40
abbrev Ie:=0xcf3033000
abbrev If:=[(yR,8),(Id,7),(yW,7),(Ie,7),(yD,7),(yJ,6),(tp,6)]
abbrev Ig:=0x4e7294a51
abbrev Ih:=0xcf3cf3cc0
abbrev Ii:=0xf0c728c0
abbrev Ij:=0xc03081400
abbrev Ik:=[(yY,10),(wL,10)]
abbrev Il:=0xefbec0ec0
abbrev Im:=0xf0c408c0
abbrev In:=0xe0b280600
abbrev Io:=0xfffffffffffffffffffffffff
abbrev Ip:=0x6db6db000
abbrev Iq:=0xefbefb000
abbrev Ir:=0xf0c7a000
abbrev Is:=0xe0b281000
abbrev It:=[(xR,12),(wm,11),(Ih,11),(Il,11),(Iq,11),(GP,10),(AX,10)]
abbrev Iu:=0x4a518c630
abbrev Iv:=[(wL,10),(EU,9),(xC,9),(wx,9),(E7,9)]
abbrev Iw:=0x118c630
abbrev Ix:=[(yL,7),(yO,7),(yR,7),(Ie,7),(yD,7),(yG,7),(yT,7)]
abbrev Iy:=0x46318c631
abbrev Iz:=0x7de6584d25d15904cd48c1c6
abbrev IA:=0xaebac0ac0
abbrev IB:=0xe79e40e40
abbrev IC:=0x1b6c06c0
abbrev ID:=0x6db6c06c0
abbrev IE:=0xd04400c0
abbrev IF:=0x60b280600
abbrev IG:=0xebae80e80
abbrev IH:=0x3bec0ec0
abbrev II:=0xefb000ec0
abbrev IJ:=0xf00008c0
abbrev IK:=0xe0b000600
abbrev IL:=[(yR,7),(zK,7)]
abbrev IM:=0xefbec0000
abbrev IN:=[(zC,9),(IA,8),(IB,8),(ID,8),(IG,8),(IH,8),(E7,8),(II,8),(IM,8)]
abbrev IP:=0x118c6318c630
abbrev IQ:=0xaebaeb000
abbrev IS:=0xebaebae80
abbrev IT:=0xb0c3a880
abbrev IU:=0xe0a280600
abbrev IV:=[(xR,11),(Il,10),(AX,9),(IQ,9),(GP,9),(IS,9)]
abbrev IW:=0x25294a30
abbrev IX:=0xaebac0000
abbrev IY:=[(zC,10),(zK,8),(zM,8),(IC,7),(C6,7),(IX,7)]
abbrev IZ:=0x2739ca50
abbrev I9:=[(yA,10),(yY,10)]
abbrev Ja:=[(wm,11),(Ih,11)]
abbrev Jb:=0x71a59440e2892832421c1180
abbrev Jc:=0x39e79e40
abbrev Jd:=0x85f7de89c89a8568547d07ce783702581400
abbrev Je:=[(wm,10),(yY,9),(zC,9),(GP,9),(wx,9),(IS,9),(AX,8),(Jc,8),(Ip,8)]
abbrev Jf:=0x139ce5294a51
abbrev Jg:=0x3c03cf
abbrev Jh:=0x1401c3
abbrev Ji:=0x8e18608df85e8dd8dc85785680a7c97887475c6144
abbrev Jj:=0xb80b8002e
abbrev Jk:=0xb6db4002d
abbrev Jl:=0xb80b80bae
abbrev Jm:=0xbae000bae
abbrev Jn:=0xbefbc0bef
abbrev Jo:=0xa0b28020c
abbrev Jp:=[(GU,9),(Jk,9),(Jl,9),(Jm,9),(F6,8),(IA,8)]
abbrev Jq:=0xf7df40f7d
abbrev Jr:=0x89f79d7dc85b81a7198d859348b4ca5495082875c6101140
abbrev Js:=B 3823
abbrev Jt:=0xd80d80db6
abbrev Ju:=B 3831
abbrev Jv:=0xd40035d75
abbrev Jw:=[(vA,10),(vN,9),(AM,9),(wr,9),(vK,7),(uI,7),(vT,6)]
abbrev Jx:=0x569494a51
abbrev Jy:=0xf00f3c0
abbrev Jz:=0x71c0007
abbrev JA:=B 3711
abbrev JB:=[(wc,10),(AI,10),(By,10),(uB,10),(tL,9),(wr,9),(Bv,8),(Jy,8),(Jz,7),(AG,8),(Hv,8),(BO,8)]
abbrev JC:=0xa5295a527394a52
abbrev JD:=0x7df7df01f
abbrev JE:=0x71a59440e88a8498087c77862042432821c1180
abbrev JF:=0x6db6db01b
abbrev JG:=0x7c07df7df
abbrev JH:=0x1c055e1d3
abbrev JI:=0x60028160c
abbrev JJ:=0x7c07df01f
abbrev JK:=0x27027027
abbrev JL:=0x37df7
abbrev JM:=0x369f3
abbrev JN:=0x36000db6
abbrev JO:=[(wG,10),(JK,8),(JL,8),(JN,7),(GF,6),(GG,6),(GH,6)]
abbrev JP:=0x52949ca50
abbrev JQ:=0xcc0cf3cf3
abbrev JR:=0x6c06db01b
abbrev JS:=[(xR,12),(JQ,11),(zV,10),(JR,10),(BH,10),(wZ,10),(Ai,8),(F4,8)]
abbrev JT:=0xa525294a30
abbrev JU:=0xd80db6db6
abbrev JV:=0x7d685581489379240d88a8498087c7786101
abbrev JW:=0xcc0cc0cc0
abbrev JX:=B 3959
abbrev JY:=0xfc0ffffff
abbrev JZ:=B 3958
abbrev J0:=0x1c0d7e9f3
abbrev J1:=0xe0028160c
abbrev J2:=0xffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev J3:=B 3957
abbrev J4:=B 3955
abbrev J5:=B 3927
abbrev J6:=B 3895
abbrev J7:=B 3703
abbrev J8:=B 3447
abbrev J9:=B 2935
abbrev Ka:=[(JU,11),(JJ,11),(uB,10),(ta,10),(JW,9),(zV,9),(JR,9)]
abbrev Kb:=0x52949ce52
abbrev Kc:=0xdc0dc0df7
abbrev Kd:=0xdf7df7
abbrev Ke:=0xd769f3
abbrev Kf:=0x8e271a8d875040e40d88c34b64a7087078064057042821017c0
abbrev Kg:=0x8e28a081f8de8dd89c81a7d97985d65d45135125d159050e4cd48c34b30a4083874461c51842822012c0
abbrev Kh:=0x3cf3cf00f
abbrev Ki:=0x8498087c7786
abbrev Kj:=0x5d7017017
abbrev Kk:=0x5d75c0017
abbrev Kl:=0x4d34d3013
abbrev Km:=0x6db01b01b
abbrev Kn:=0x6db6c001b
abbrev Ko:=0x75d75d000
abbrev Kp:=0x3c03cf00f
abbrev Kq:=0x1d455e013
abbrev Kr:=0x60b28100c
abbrev Ks:=B 4055
abbrev Kt:=[(BZ,10),(Kj,10),(Kk,10),(GZ,10),(tu,10),(Kl,10),(Km,9),(Kn,9),(Ko,9),(Kp,9),(JR,9)]
abbrev Ku:=0x42108421084210
abbrev Kv:=0x4e739ce5294a52
abbrev Kw:=0xdb6000db6
abbrev Kx:=0xcf3033cf3
abbrev Ky:=0xf00328f3
abbrev Kz:=0xf80fbefbe
abbrev KA:=0x180d3e9b2
abbrev KB:=0xe0028060c
abbrev KC:=0x270279e7
abbrev KD:=0x240269e3
abbrev KE:=0x3001004
abbrev KF:=0xcc0cc0cf3
abbrev KG:=0xb40b6d02d
abbrev KH:=B 4085
abbrev KI:=[(Kz,12),(Kc,11),(JJ,11),(wL,10),(uB,10),(ta,10),(KF,9),(EU,9),(xC,9),(zV,9),(zX,9),(JR,9),(wx,9),(KG,9)]
abbrev KJ:=0x210842108421084210
abbrev KK:=0x294a5294a52739ca51
abbrev KL:=0x71a40e2882042431021c1180
abbrev KM:=0x1b6c06db
abbrev KN:=0x1d75d740
abbrev KO:=[(wG,10),(AI,10),(By,10),(uB,10),(AK,9),(Bc,9),(KM,9),(KN,9),(wr,9),(zV,9)]
abbrev KP:=0x2739ce7394a52
abbrev KQ:=0x5c05d75d7
abbrev KR:=0x1c05561d3
abbrev KS:=0x400081404
abbrev KT:=0x9c09e79e7
abbrev KU:=0xdc0df7df7
abbrev KV:=0x1c0d769f3
abbrev KW:=0xc00081404
abbrev KX:=0x3ffffffffffffffffffffffffffff
abbrev KY:=[(KQ,11),(KT,11)]
abbrev KZ:=0xfbe03efbe
abbrev K0:=0x279e7027
abbrev K1:=0x279e79e7
abbrev K2:=0x249669e3
abbrev K3:=0x37df7df7
abbrev K4:=0x34d769f3
abbrev K5:=[(AP,11),(K1,11)]
abbrev K6:=0x3df7df7d
abbrev K7:=0x34d7c971
abbrev K8:=0xffffffffffffffffffffffffffffffffff
abbrev K9:=0x1f01f7df
abbrev La:=0x1401e1d3
abbrev Lb:=0xb00160c
abbrev Lc:=[(wG,10),(By,10)]
abbrev Ld:=0x7df01f7df
abbrev Lf:=0x1d401e1d3
abbrev Lg:=0x60b00160c
abbrev Lh:=0x7df7c07df
abbrev Li:=0x1d45401d3
abbrev Lj:=0x60b28060c
abbrev Lk:=0xbc0befbef
abbrev Ll:=0x1c096e9e3
abbrev Lm:=0xa0028120c
abbrev Ln:=0x9e70279e7
abbrev Lo:=0xbef02fbef
abbrev Lp:=0x1e402e9e3
abbrev Lq:=0xa0b00120c
abbrev Lr:=[(Ln,11),(Gv,11)]
abbrev Ls:=0xdf7037df7
abbrev Lu:=0x1f40369f3
abbrev Lv:=0xc03001404
abbrev Lw:=0x3fffffffffffffffffffffffffffffff
abbrev Lx:=[(HO,11),(Ln,11)]
abbrev Ly:=[(zV,9),(JR,9),(BH,9),(wx,9)]
abbrev Lz:=0xdf7000df7
abbrev LA:=0xdf7037037
abbrev LB:=0xdc0037df7
abbrev LC:=[(yY,9),(HO,9),(HS,9),(Lz,9),(LA,9),(Cm,9),(Ln,9),(Cp,9),(LB,9)]
abbrev LD:=0x118c6318c631
abbrev LE:=0xdf7dc0df7
abbrev LF:=[(By,9),(zX,9)]
abbrev LG:=0x75d75d01d
abbrev LH:=[(yY,9),(zC,9)]
abbrev LI:=0xefb03bec0
abbrev LJ:=0xf003a8c0
abbrev LK:=0xe0b001600
abbrev LL:=[(yY,9),(GP,9)]
abbrev LM:=[(By,9),(wc,8),(wG,8),(Bc,8),(Av,8)]
abbrev LN:=0x7df01f01f
abbrev LO:=0xbef02f02f
abbrev LP:=0xe0b28160c
abbrev LQ:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev LR:=[(Bf,12),(Bm,12),(Gk,12),(Gw,12),(zO,12),(Jn,12),(Jq,12),(vA,9),(EC,9),(Jl,9)]
abbrev LS:=0x2b5aca5294a52
abbrev LT:=[(JD,12),(Bm,12),(AP,11),(zC,10),(Ib,9),(JF,10),(wm,10),(AX,9)]
abbrev LU:=0xad295a4e52
abbrev LV:=[(Kd,11),(JJ,11),(CS,11),(JU,11),(Cp,11),(Kc,11),(Il,11)]
abbrev LW:=0x4e739ce73
abbrev LX:=B 4015
abbrev LY:=[(Bf,13),(JD,13),(Bm,13)]
abbrev LZ:=[(Kw,10),(Bf,12),(JD,12),(Bm,12),(Gw,12),(Kx,11),(Il,11),(tO,9),(AG,9),(AX,9),(Ip,9)]
abbrev L0:=0x56b5ace7294a54
abbrev L1:=[(JG,12),(KU,12),(KZ,12),(K3,12),(K6,12),(Ld,12),(Lh,12),(Lk,12),(Lo,12),(Jn,12),(Ls,12),(Jq,12),(JD,12)]
abbrev L2:=0x1294a5294a5294a52
abbrev L3:=[(Gw,12),(zO,12),(Ao,11),(JJ,11),(CS,11),(Gd,11),(Gk,11),(Ls,11),(LE,11),(wi,10),(CQ,10),(JF,10),(wm,10),(LG,10),(Ih,10),(LI,10),(Il,10),(LN,10),(LO,10),(HH,10),(GI,10),(AP,10)]
abbrev L4:=0x2108421084210842108421084210
abbrev L5:=0x294a5294a5294a52939ce739ce52
lemma L6:(((((((j2 sr 41155 4616 st)&&(j2 sw sy sA sB))&&(j2 sG 25027 4100 sH))&&(j2 sI 90579 5124 sK))&&((((j2 sO sP sQ sR)&&(j2 sV sW sX sY))&&(j2 ta tb tc td))&&(j2 tj 82257 5124 st)))&&((((j2 tm 49473 4620 tn)&&(j2 tw tx ty sY))&&(j2 tE tF 1548 tn))&&(j2 tG tH 5644 tI)))&&((((j2 tO tP tQ sR)&&(j2 uB uC uD td))&&(j2 uI 57795 4620 sB))&&(j2 uQ uR uS sK)))=true:=by decide +kernel
lemma L9:(((((((j2 vu vv vw vx)&&(j2 vA vB vC vD))&&(j2 vK vL vM tn))&&(j2 vN vO vQ vR))&&((((j2 vV vW vX tI)&&(j2 v4 v6 vX tn))&&(j2 wc wd we wf))&&(j2 wi wj wk vx)))&&((((j2 wr wt wu wv)&&(j2 wG wH wI sR))&&(j2 wW wX wY vR))&&(j2 wZ xA xB wf)))&&((((j2 xN xO xP tI)&&(j2 xR xT xU xV))&&(j2 yL yM yN tI))&&(j2 yY yZ y3 wv)))=true:=by decide +kernel
lemma Ma:(((((((j2 zF zG vM tI)&&(j2 zO zP zQ zR))&&(j2 Ao Ap Aq Ar))&&(j2 Av Aw 5644 Ax))&&((((j2 AP AQ AR sY)&&(j2 A7 Ba Bb wf))&&(j2 Bf Bg Bh Bi))&&(j2 Bp Bq vC xV)))&&((((j2 By Bz BA wf)&&(j2 BL BM BN vR))&&(j2 BO BP BN wv))&&(j2 Bm BR BS Bi)))&&((((j2 Cm Cn wI Co)&&(j2 CK CL CM Co))&&(j2 CS CT CU Ar))&&(j2 C8 Da Db vx)))=true:=by decide +kernel
lemma Mb:(((((((j2 Di Dj Dk tI)&&(j2 DB DC DD vx))&&(j2 EC ED EE wf))&&(j2 ER ES ET wf))&&((((j2 EV EW EX EY)&&(j2 Fx Fy Fz FA))&&(j2 F6 F7 Ga vD))&&(j2 Gd Gf Gg Gh)))&&((((j2 Go Gp Gq vx)&&(j2 Gr Gs Gu xV))&&(j2 Gw Gx Gy Bi))&&(j2 GI GJ BA Ar)))&&((((j2 GP GQ GR vD)&&(j2 DG GW GX vx))&&(j2 Ha Hb Hc tI))&&(j2 Hg Hh Hi vR)))=true:=by decide +kernel
lemma Mc:(((((((j2 Ho Hp Hq vx)&&(j2 Hv Hw Hx wv))&&(j2 Hz HA yN sR))&&(j2 HE HF vM Ax))&&((((j2 HH HI GR xV)&&(j2 HO HP HQ sY))&&(j2 Ih Ii Ij Ar))&&(j2 Il Im In Io)))&&((((j2 Iq Ir Is vx)&&(j2 ID IE IF wf))&&(j2 II IJ IK EY))&&(j2 IS IT IU vx)))&&((((j2 Jg Jh vX tI)&&(j2 Jn CL Jo Bi))&&(j2 JG JH JI Gh))&&(j2 JL JM 5124 vR)))=true:=by decide +kernel
lemma Md:(((((((j2 JY J0 J1 J2)&&(j2 Kd Ke uD vD))&&(j2 JD Kq Kr Bi))&&(j2 Kx Ky y3 sY))&&((((j2 Kz KA KB Gh)&&(j2 KC KD KE td))&&(j2 KQ KR KS Co))&&(j2 KU KV KW KX)))&&((((j2 K1 K2 tQ Co)&&(j2 K3 K4 AR KX))&&(j2 K6 K7 Gu K8))&&(j2 K9 La Lb xV)))&&((((j2 Ld Lf Lg Bi)&&(j2 Lh Li Lj zR))&&(j2 Lk Ll Lm K8))&&(j2 Lo Lp Lq Gh)))=true:=by decide +kernel
lemma Me:(((j2 Ls Lu Lv Lw)&&(j2 LI LJ LK vx))&&(j2 c9 g4 LP LQ))=true:=by decide +kernel
lemma Mf:(((((((a7 sr 0 0 5 dk)&&(a7 sw 16 18 8 [(su,6)]))&&(a7 sG 0 0 5 dk))&&(a7 sI 16 18 8 [(sG,6)]))&&((((a7 sO sT sU 10 sS)&&(a7 sV 16 16 11 [(sO,11)]))&&(a7 sI 16 17 7 [(sG,6)]))&&(a7 ta tf tg 10 te)))&&((((a7 sV 16 16 11 [(ta,11)])&&(a7 tj 0 0 5 dk))&&(a7 sw 16 17 7 [(tj,6)]))&&(a7 tm 0 0 6 dk)))&&((((a7 sO sT ts 10 tr)&&(a7 tw 16 16 11 [(tu,11)]))&&(a7 tE 0 0 5 dk))&&(a7 tG sT tK 8 tJ)))=true:=by decide +kernel
lemma Mg:(((((((a7 tO 16 16 9 [(tL,9)])&&(a7 uB 16 16 9 [(sI,9)]))&&(a7 uB 16 16 9 [(tV,9)]))&&(a7 uB uF uG 9 uE))&&((((a7 uI 16 17 8 [(tm,7)])&&(a7 sI 16 16 6 [(sG,6)]))&&(a7 uQ 16 16 6 [(t4,6)]))&&(a7 sV uF vr 11 vq)))&&((((a7 vu 16 16 11 [(vs,11)])&&(a7 vA 16 16 9 [(vy,9)]))&&(a7 tm 0 0 5 dk))&&(a7 uI 16 18 8 [(tm,6)])))&&((((a7 vK 0 0 6 dk)&&(a7 vN 528 561 8 vS))&&(a7 uI 16 16 7 [(tm,7)]))&&(a7 vV 16 17 7 [(vT,6)])))=true:=by decide +kernel
lemma Mh:(((((((a7 vN 16 16 6 [(tm,6)])&&(a7 v4 0 0 5 dk))&&(a7 wc 16 16 9 [(uI,9)]))&&(a7 wc 16 16 9 [(vH,9)]))&&((((a7 wc 16 16 9 [(vN,9)])&&(a7 wc tf wh 9 wg))&&(a7 wi 528 528 10 wl))&&(a7 tG 528 561 8 wo)))&&((((a7 wr 16912 18992 9 ww)&&(a7 uI 16 16 6 [(tm,6)]))&&(a7 wG 16 16 9 [(sI,9)]))&&(a7 wG 16 16 9 [(vH,9)])))&&((((a7 wG 16 16 9 [(sw,9)])&&(a7 wG uF wK 9 wJ))&&(a7 wr 16 16 9 [(vy,9)]))&&(a7 wG 16 17 8 [(sI,7)])))=true:=by decide +kernel
lemma Mi:(((((((a7 wW 16 16 6 [(tC,6)])&&(a7 wZ 16 17 8 [(wW,7)]))&&(a7 wr tf xI 8 xH))&&(a7 tG 16 16 6 [(tm,6)]))&&((((a7 xN 16 16 6 [(xE,6)])&&(a7 xR 16 16 10 [(wx,10)]))&&(a7 xR 16 16 10 [(wL,10)]))&&(a7 xR 16 17 10 [(wN,9)])))&&((((a7 xR 16 17 10 [(wR,9)])&&(a7 xR tf xY 10 xX))&&(a7 tO 16912 17968 9 x3))&&(a7 yL 16 16 7 [(yJ,7)])))&&((((a7 yL 16 16 6 [(yJ,6)])&&(a7 yY 16 16 9 [(yD,9)]))&&(a7 yY 16 16 9 [(yG,9)]))&&(a7 yY 528 593 9 y5)))=true:=by decide +kernel
lemma Mj:(((((((a7 yY tf zB 9 zA)&&(a7 zF 16 18 8 [(zE,6)]))&&(a7 xN 16 17 7 [(zJ,6)]))&&(a7 zO zT zU 12 zS))&&((((a7 Ao At Au 11 As)&&(a7 Av sT Az 9 Ay))&&(a7 Ao AE AF 11 AD))&&(a7 AP 16 16 10 [(tO,10)])))&&((((a7 AP 16 16 10 [(AG,10)])&&(a7 AP 16 16 10 [(uB,10)]))&&(a7 AP uF AU 10 AT))&&(a7 vN 16 16 7 [(tm,7)])))&&((((a7 xN 16 16 7 [(xE,7)])&&(a7 vA 16912 17968 9 AW))&&(a7 wc 16 16 8 [(vH,8)]))&&(a7 A7 16 16 8 [(AZ,8)])))=true:=by decide +kernel
lemma Mk:(((((((a7 Bf 16 16 12 [(Ao,12)])&&(a7 Bf Bk Bl 12 Bj))&&(a7 Bp 16 16 10 [(vA,10)]))&&(a7 tG 16 17 8 [(tm,7)]))&&((((a7 tG 16 18 8 [(tE,6)])&&(a7 vN 16 17 8 [(vK,7)]))&&(a7 zF 16 17 7 [(zE,6)]))&&(a7 sw 16 16 6 [(tj,6)])))&&((((a7 vK 0 0 5 dk)&&(a7 By 16 16 9 [(tG,9)]))&&(a7 By 16 16 9 [(vN,9)]))&&(a7 By BC BD 9 BB)))&&((((a7 BL 16 16 6 [(uA,6)])&&(a7 BO 16 16 7 [(BL,7)]))&&(a7 Bm 16 17 12 [(Bo,11)]))&&(a7 Bm 16 17 12 [(Br,11)])))=true:=by decide +kernel
lemma Ml:(((((((a7 Bm 16 16 12 [(sV,12)])&&(a7 Bm uF BV 12 BU))&&(a7 tw uF vr 11 Cl))&&(a7 Cm 16 16 11 [(wG,11)]))&&((((a7 AP uF CJ 11 CI)&&(a7 CK 16 16 11 [(vs,11)]))&&(a7 AP 528 528 10 CO))&&(a7 CS 16 16 11 [(ta,11)])))&&((((a7 tO 16 16 7 [(tL,7)])&&(a7 Bf 16 17 12 [(AP,11)]))&&(a7 Bf 16 17 12 [(CQ,11)]))&&(a7 Bf 16 16 12 [(AP,12)])))&&((((a7 Bf Bk C1 12 C0)&&(a7 BL 16 18 8 [(uA,6)]))&&(a7 C8 16912 20050 11 Dc))&&(a7 Di 16 16 7 [(xE,7)])))=true:=by decide +kernel
lemma Mm:(((((((a7 wZ sT tK 9 Dp)&&(a7 vN 16 17 8 [(tm,7)]))&&(a7 DB sT DF 11 DE))&&(a7 wi 16 16 10 [(vA,10)]))&&((((a7 Bf 528 528 11 DK)&&(a7 Ao DN DO 10 DM))&&(a7 Ao 16 16 10 [(uB,10)]))&&(a7 tG 16 17 7 [(tm,6)])))&&((((a7 Ao BC DR 10 DQ)&&(a7 Ao BC DV 10 DU))&&(a7 Bf 16 16 11 [(Ao,11)]))&&(a7 Bf 16 16 11 [(AP,11)])))&&((((a7 Bf 16 16 11 [(wi,11)])&&(a7 vA 16 16 8 [(tL,8)]))&&(a7 zF 16 16 6 [(vK,6)]))&&(a7 By zT DZ 8 DY)))=true:=by decide +kernel
lemma Mn:(((((((a7 v4 0 0 4 dk)&&(a7 EC 16912 20081 8 EF))&&(a7 Bf DN EH 11 EG))&&(a7 wc 16 16 7 [(vN,7)]))&&((((a7 vA 16 16 7 [(vy,7)])&&(a7 A7 528 528 7 EI))&&(a7 wi sT EK 9 EJ))&&(a7 uB 16 17 7 [(tj,6)])))&&((((a7 wG 16 16 7 [(vH,7)])&&(a7 Av 16 16 7 [(tG,7)]))&&(a7 AP zT EN 9 EM))&&(a7 Bf tf EP 11 EO)))&&((((a7 ER 16 16 9 [(zY,9)])&&(a7 EV 528 528 8 EZ))&&(a7 Fx 16 16 8 [(E9,8)]))&&(a7 xR 16 17 10 [(zY,9)])))=true:=by decide +kernel
lemma Mo:(((((((a7 xR 16 16 10 [(ER,10)])&&(a7 xR DN FD 10 FC))&&(a7 xR tf FG 10 FE))&&(a7 wW 16 17 8 [(tC,7)]))&&((((a7 Di 16 17 8 [(xE,7)])&&(a7 xR 16 17 11 [(ER,10)]))&&(a7 xR tf FU 11 FT))&&(a7 xR sT FW 11 FV)))&&((((a7 xR sT FY 11 FX)&&(a7 xR BC F0 11 FZ))&&(a7 Fx 16 16 9 [(E9,9)]))&&(a7 xR 16 17 11 [(wx,10)])))&&((((a7 xR 16 17 11 [(xC,10)])&&(a7 xR DN F2 11 F1))&&(a7 xR BC F0 11 F3))&&(a7 wZ 16 16 7 [(F4,7)])))=true:=by decide +kernel
lemma Mp:(((((((a7 F6 528 528 7 Gb)&&(a7 Gd 16 16 11 [(xR,11)]))&&(a7 Gd 16 15 11 [(xR,12)]))&&(a7 Gd DN Gj 11 Gi))&&((((a7 tG 16 18 8 [(tm,6)])&&(a7 zF 16 17 8 [(vK,7)]))&&(a7 zF 16 16 7 [(vK,7)]))&&(a7 By 16 16 9 [(zF,9)])))&&((((a7 By BC Gn 9 Gm)&&(a7 Go 16 16 10 [(By,10)]))&&(a7 Gr 16 16 10 [(By,10)]))&&(a7 Gw 528 528 11 Gz)))&&((((a7 Gw 16 15 11 [(GA,12)])&&(a7 GI tf GM 10 GK))&&(a7 Gw 16 16 11 [(GI,11)]))&&(a7 GI 16 16 10 [(By,10)])))=true:=by decide +kernel
lemma Mq:(((((((a7 Gw 528 528 11 GN)&&(a7 Gw 16 16 12 [(GA,12)]))&&(a7 GP DN GT 8 GS))&&(a7 Gw DN EH 11 GV))&&((((a7 F6 16 16 8 [(AV,8)])&&(a7 DG 16912 17968 10 GY))&&(a7 Gw 16 16 11 [(Dd,11)]))&&(a7 Gw 528 561 11 G1)))&&((((a7 wW 16 18 8 [(tC,6)])&&(a7 Di 16 18 8 [(xE,6)]))&&(a7 Ha 16 19 8 [(v4,5)]))&&(a7 Hg 16 16 7 [(Hf,7)])))&&((((a7 GP 16912 17969 9 Hj)&&(a7 Ho 16 17 10 [(wW,9)]))&&(a7 Ho 16 17 10 [(Dl,9)]))&&(a7 Ho 16 16 10 [(wZ,10)])))=true:=by decide +kernel
lemma Mr:(((((((a7 Ho 16 17 10 [(Hd,9)])&&(a7 Ho 16 16 10 [(GP,10)]))&&(a7 Ho 16 17 10 [(Hk,9)]))&&(a7 Ho zT Hs 10 Hr))&&((((a7 Gw 528 528 11 Ht)&&(a7 Hv 16 16 7 [(Hu,7)]))&&(a7 Hz 528 528 7 HB))&&(a7 EV 16 16 7 [(AV,7)])))&&((((a7 HE 16 16 7 [(zF,7)])&&(a7 HH tf HK 9 HJ))&&(a7 GI sT EK 9 HM))&&(a7 HO 528 528 8 HR)))&&((((a7 Gw At HX 11 HW)&&(a7 Bp 528 528 10 HY))&&(a7 zO 16 16 11 [(HZ,11)]))&&(a7 wi 528 528 10 Ia)))=true:=by decide +kernel
lemma Ms:(((((((a7 uI 16 18 8 [(sG,6)])&&(a7 yL 16 17 8 [(yJ,7)]))&&(a7 yY 16 16 9 [(yL,9)]))&&(a7 yY 16 16 9 [(Ib,9)]))&&((((a7 yY zT Ig 9 If)&&(a7 Ih 528 528 10 Ik))&&(a7 Il 16 16 10 [(zC,10)]))&&(a7 Iq 16 16 10 [(Ip,10)])))&&((((a7 zO zT Iu 12 It)&&(a7 zO 16 16 12 [(xR,12)]))&&(a7 zO 16 16 11 [(Ih,11)]))&&(a7 xR DN Iw 10 Iv)))&&((((a7 zO 16 16 11 [(xR,11)])&&(a7 yY zT Iy 8 Ix))&&(a7 ID 16 16 7 [(IC,7)]))&&(a7 II 528 528 7 IL)))=true:=by decide +kernel
lemma Mt:(((((((a7 Il uF IP 9 IN)&&(a7 IS 16 16 8 [(IG,8)]))&&(a7 zO tf IW 11 IV))&&(a7 Il tf IZ 10 IY))&&((((a7 zO 16 16 11 [(Il,11)])&&(a7 Ih 528 528 10 I9))&&(a7 Ih 16 16 10 [(yY,10)]))&&(a7 zO 528 528 11 Ja)))&&((((a7 zO 16 16 11 [(wm,11)])&&(a7 zO uF Jf 11 Je))&&(a7 Jg 16 19 8 [(v4,5)]))&&(a7 Jg 16 18 8 [(v4,6)])))&&((((a7 DG 16 16 10 [(AI,10)])&&(a7 Jn 16 18 11 [(Jg,9)]))&&(a7 Jn 16 16 11 [(vu,11)]))&&(a7 Jn 16 18 11 [(Jj,9)])))=true:=by decide +kernel
lemma Mu:(((((((a7 Jn tf zB 11 Jp)&&(a7 wi zT Jx 11 Jw))&&(a7 Bf 16 17 12 [(wi,11)]))&&(a7 Bf 16 16 12 [(wi,12)]))&&((((a7 Bf AE JC 12 JB)&&(a7 JG 16 16 12 [(Ao,12)]))&&(a7 JL 16 16 7 [(sI,7)]))&&(a7 Cm 16 16 10 [(wG,10)])))&&((((a7 Cm zT JP 10 JO)&&(a7 Gd 16 16 12 [(xR,12)]))&&(a7 Gd BC JT 12 JS))&&(a7 JY 16 17 13 [(Ao,12)])))&&((((a7 JY 16 16 13 [(JG,13)])&&(a7 JY 16 17 13 [(JJ,12)]))&&(a7 JY 16 16 13 [(Gd,13)]))&&(a7 JY 16 17 13 [(Df,12)])))=true:=by decide +kernel
lemma Mv:(((((((a7 JY zT Kb 13 Ka)&&(a7 Kd 16 16 10 [(uB,10)]))&&(a7 Av 16 16 9 [(tG,9)]))&&(a7 Hv 16 16 8 [(zF,8)]))&&((((a7 JD 16 17 12 [(Kh,11)])&&(a7 JD 16 17 12 [(tw,11)]))&&(a7 JD 16 16 12 [(tw,12)]))&&(a7 JD 16 16 12 [(C8,12)])))&&((((a7 JD Ku Kv 12 Kt)&&(a7 Kx 16 16 10 [(yY,10)]))&&(a7 tO 16 16 8 [(tL,8)]))&&(a7 JG 16 16 11 [(Ao,11)])))&&((((a7 Kz 16 16 11 [(Df,11)])&&(a7 KC 16 16 8 [(JK,8)]))&&(a7 JY 16 17 13 [(JG,12)]))&&(a7 JY 16 17 13 [(CS,12)])))=true:=by decide +kernel
lemma Mw:(((((((a7 JY KJ KK 13 KI)&&(a7 Bf 16 16 12 [(DG,12)]))&&(a7 Bf Bk KP 12 KO))&&(a7 KQ 16 16 10 [(uB,10)]))&&((((a7 KU 528 528 11 KY)&&(a7 K1 16 16 10 [(K0,10)]))&&(a7 K3 528 528 11 K5))&&(a7 K6 16 16 11 [(GI,11)])))&&((((a7 K9 528 528 10 Lc)&&(a7 Ld 16 16 11 [(K9,11)]))&&(a7 Lh 16 16 11 [(DG,11)]))&&(a7 Lk 16 16 11 [(CS,11)])))&&((((a7 Lo 528 528 11 Lr)&&(a7 HO 16 16 10 [(wG,10)]))&&(a7 Ls 528 528 11 Lx))&&(a7 Gd sT sU 10 Ly)))=true:=by decide +kernel
lemma Mx:((((((a7 Cm 16 16 8 [(wG,8)])&&(a7 Ls uF LD 10 LC))&&(a7 Gr 528 528 9 LF))&&(((a7 Ih 528 528 9 LH)&&(a7 LI 528 528 9 LL))&&(a7 K9 DN Iw 9 LM)))&&(((a7 c9 Bk LS 14 LR)&&(a7 c9 BC LU 14 LT))&&(a7 c9 zT LW 14 LV)))&&((((a7 c9 16912 17969 14 LY)&&(a7 c9 Ku L0 14 LZ))&&(a7 c9 At L2 14 L1))&&(a7 c9 L4 L5 14 L3)))=true:=by decide +kernel
lemma My:(((((((X (Y 0x71a69070f3ce68d34c6094073863441033020813c0) su sr sv ss)&&(a6 sx sv))&&(X (Y 0x8e081e8dd8dc81181078a748446144) sC sw sD sx))&&(X (Y sF) sE sw sD sx))&&((((a6 sJ sv)&&(X (Y sM) sL sI sD sJ))&&(X (Y 0x8e08df8de8d07ce78d80c80a7c8787446144100) sN sI sD sJ))&&(X (Y 0x7977938d07ce40d78c78a5c84c74863454441423411c0) sZ sI s3 sJ)))&&((((X (Y 0x8e081f8d78148138d18d050e80c7ca5c85074c6445444282401140) s4 sI s3 sJ)&&(X (Y 0x8e081f7de5d35128d080e7cd78c5ca5084c74861851442822011c0) s5 sI s3 sJ))&&(X (Y 0x8e08df8de5125d18d078e7cd80c80a7c87875c65044c2481440) s6 sI s3 sJ))&&(a6 s7 sv)))&&((((X (Y 0x5d45135d25d15d040e38d50a4c84874461c5144282201180) s8 sI s3 s7)&&(X (Y 0x8e081e8178145128d040e80d78c78a5c8507486185444302141180) s9 sI s3 s7))&&(X (Y 0x7de6585d150e48d4cc040) sV sV th s3))&&(X (Y sF) sE sw ti sJ)))=true:=by decide +kernel
lemma Mz:(((((((X (Y 0x8e081f8dd81a8198d18d068e80c7ca748687646445444282401140) sL sI ti sJ)&&(X (Y 0x8e081e8dd8dc81a69181070e60c78a748446205144282180) sC sw ti tk))&&(X (Y 0x8df8de8dd7997d18cf7ce74d44c789748646603442340) tp tm tq ss))&&(a6 ti tq))&&((((X (Y 0x8e27d77d68148d379245044d144141) tu ta tv s3)&&(X (Y 0x8e27de75c6585d659145050e48d4cc144040) sV tw tz tv))&&(X (Y tA) sV tw tv tv))&&(X (Y 0x75a5d444e8058c27c1780) sV sV tB sD)))&&((((X (Y tD) tC tm ss ss)&&(X (Y tN) tL tG tM ss))&&(X (Y 0x81f7de8dd8dc71a8178165947d17d040e7847425c1440) tR tO tq tM))&&(a6 tS sv)))&&((((X (Y 0x30a388347406100) sI sI tT tS)&&(X (Y 0x346201380) sG sG tM sv))&&(a6 tU tM))&&(X (Y 0x51040e48d4cc4ca3481c6484302181180) tV sI tW tU)))=true:=by decide +kernel
lemma MA:(((((((X (Y 0x40c30a388347286100) tX sG sv sv)&&(X (Y 0x4d250e4cd48c1c6040) tY sG sv sv))&&(X (Y 0x59458e50d48c30a388287346101040) tZ sG sv sv))&&(X (Y 0x59259058d508487406101) t4 sG sv sv))&&((((X (Y 0x5934d050e40d58c5084c7406101100) t6 sG sv sv)&&(X (Y 0x51251048e4cc4ca488346101100) t7 tj a3 a3))&&(X (Y 0x59050e4cc1c6040) uA tj a3 a3))&&(a8 sv cP tS)))&&((((a8 sv cU tT)&&(a8 sv cV tW))&&(a8 sv cY sJ))&&(X (Y 0x8df8d68147d381281181058e40d7cc7ca7885c74463451444c23411c0) ta uB tq sv)))&&((((X (Y 0x3862423c0) tm tm uH ss)&&(a6 uJ uH))&&(X (Y 0x8dd7997d87d18cf7ce74d34c7897486476063454431421c1040) uK uI uL uJ))&&(X (Y 0x8dd6587d77936128cf7ce78d74c6496085c74c63454831421c0) uM uI uL uJ)))=true:=by decide +kernel
lemma MB:(((((((X (Y 0x348302181) sG sG uH sv)&&(X (Y 0x8e08de81d6987975d48d28d080e78d74c68a6085c7506405484282141100) uN sI uO uH))&&(X (Y 0x8e08dd8dc71a81781659479179040e7445c2440) uT uQ uO sv))&&(X (Y sM) sL sI tq sv))&&((((X (Y 0x59258d508487406204101380) t4 sG tM sv)&&(a6 uU tM))&&(X (Y 0x8e08df8dd8dc71a8198187d77d66545d375251165058e48d5cc4c4442340) uV uQ uL uU))&&(X (Y 0x8df8de8d18ce7c87874462051421c1180) uW sG uO sv)))&&((((a8 uL b9 uX)&&(a6 uX sD))&&(a8 uL cU uY))&&(a6 uY th)))&&((((a8 uL cV uZ)&&(a6 uZ s3))&&(a8 uL cW vm))&&(a6 vm ti)))=true:=by decide +kernel
lemma MC:(((((((a8 uL cY vn)&&(a6 vn tz))&&(a8 uL cZ vo))&&(a6 vo tv))&&((((a8 uL dg vp)&&(a6 vp tB))&&(a6 uL tq))&&(a6 uL uO)))&&((((X (Y vt) vs sO ti ti)&&(X (Y 0x7de5d150e48d4cc040) ta ta th s3))&&(X (Y vz) vy tG ss ss))&&(X (Y vE) vA vA tM ss)))&&((((a6 tT ss)&&(a6 vF ss))&&(X (Y vJ) vH uI vI vG))&&(X (Y 0x68f603302) vK vK uH sv)))=true:=by decide +kernel
lemma MD:(((((((X (Y vU) vT tE ss ss)&&(X (Y 0x6d5694653) vY vV ss ss))&&(X (Y vJ) vZ vN a3 a3))&&(X (Y 0x6d96d86d565461350f3cd4cc3093c8207506343302181) v7 v4 ss v5))&&((((a8 ss b9 tT)&&(a8 ss cP vF))&&(a8 ss cW vI))&&(a8 ss cY uJ)))&&((((X (Y vJ) wc wc tM ss)&&(X (Y wn) wm wi tq tM))&&(X (Y 0x40f40e2892883c6204103102380) tC tm uH ss))&&(X (Y vz) vy tG uH uH)))&&((((X (Y wq) wp uI uH uH)&&(X (Y 0x85f7de8d78d485184e7cb7c87835c24412c0) wx wr uH uH))&&(a6 wy uH))&&(X (Y vJ) vH uI wz wy)))=true:=by decide +kernel
lemma ME:(((((((X (Y vJ) vH uI sv uH)&&(X (Y wB) wA uI sv ss))&&(X (Y wD) wC uI a3 a3))&&(X (Y 0x71068e60c) wE tj a3 a3))&&((((X (Y 0x71068e64c1c6040) wF tj a3 a3)&&(a8 sv cW wz))&&(X (Y 0x8e289f8de8dc89a7d97986965935927117105ce4cd64c34b64a5884471c64c44824412c0) wL wG v5 sv))&&(X (Y wP) wN uI wO wM)))&&((((a6 wQ uH)&&(X (Y 0x4d25d15ce58d34b30a5883874064c44824412c0) wR sI wS wQ))&&(X (Y wT) wx wr ss ss))&&(X (Y 0x8e289f8de8dc89a7d97984d25d15ce58d34b30a5883874064c44824412c0) wL wG wU sv)))&&((((X (Y 0x30a4083473861842821c1200) sI sI ss sv)&&(X (Y wV) wL wG tq ss))&&(X (Y tD) tC tm a3 a3))&&(X (Y xD) xC wZ tq sv)))=true:=by decide +kernel
lemma MF:(((((((X (Y wq) wp uI a3 a3)&&(X (Y xF) xE tm a3 a3))&&(X (Y 0x5534d254e38d4c82074833421c0) xG tm a3 a3))&&(X (Y wT) wx wr a3 a3))&&((((X (Y xK) xJ tG a3 a3)&&(X (Y xM) xL uI a3 a3))&&(X (Y 0x8e28e18db8998587d77d66156537d25cf58d64c64b4ca6493472832411c0) xQ xN a3 a3))&&(a8 tq cY xS)))&&((((a6 xS uH)&&(a8 tq cZ xW))&&(a6 xW v5))&&(a8 tq dh wO)))&&((((a8 tq di wS)&&(a8 tq cU th))&&(a6 th ss))&&(a8 tq cV s3)))=true:=by decide +kernel
lemma MG:(((((((a6 s3 wU)&&(X (Y tN) tL tG sv uH))&&(X (Y 0x59351270f68e64d60c5895084c74863441033023c1380) xZ uI sv ss))&&(X (Y yC) yA tO yB sv))&&((((X (Y yE) yD uI vF vF)&&(X (Y yE) yD uI yF tT))&&(X (Y yI) yG uI yH wQ))&&(X (Y 0x65865070f64e40d30a6094081c63432821c0) yJ tm yK ss)))&&((((X (Y yP) yO yL uH yK)&&(X (Y yQ) yJ tm yB ss))&&(X (Y yQ) yJ tm a3 a3))&&(X (Y yS) yR yL a3 a3)))&&((((X (Y yI) yG uI a3 a3)&&(X (Y yU) yT uI a3 a3))&&(X (Y 0x8e28918d08cf88e44b78a7894484032c2280) yV tm a3 a3))&&(X (Y yX) yW tm a3 a3)))=true:=by decide +kernel
lemma MH:(((((((a8 yB cU vF)&&(a8 yB cW yF))&&(a8 yB cX yH))&&(a8 yB cY y4))&&((((a6 y4 uH)&&(a6 y4 yB))&&(X (Y zD) zC yY tq yB))&&(X (Y 0x70f70e6cc6ca609308384203202200) zE tE sv tM)))&&((((X (Y 0x75c75a45044e2892c4283242180) zH zF zI sx)&&(X (Y 0x6d565461350f3c93483074c31c21c1040) zJ v4 sv v5))&&(X (Y zL) zK xN zI s7))&&(X (Y zN) zM xN zI s7)))&&((((a6 zI tq)&&(a6 zI yB))&&(X (Y zW) zV wr uH uH))&&(X (Y 0x59459340e40d4ca5495082874865045434c2101480) zX wr uH uH)))=true:=by decide +kernel
lemma MI:(((((((X (Y 0x5104ca348484302181) uB uB uH sv)&&(X (Y zZ) zY tG uH uH))&&(X (Y Aj) Ai uI uH uH))&&(X (Y Al) Ak uI uH uH))&&((((X (Y 0x59259058d549508487406101) Am uI uH uH)&&(X (Y 0x55459058e58d48a509408547286503482401280) An uI uH uH))&&(X (Y 0x59451230a4083473861842821c1200) uB uB ss sv))&&(X (Y Aj) Ai uI ss ss)))&&((((X (Y 0x59340d58a5495084c7486101) AA Av ss ss)&&(X (Y 0x59451340e40d50a5494c85874865845435024c1480) AB Av ss ss))&&(X (Y zZ) zY tG ss ss))&&(X (Y Al) Ak uI ss ss)))&&((((X (Y 0x59459340e40d4ca5495082875045434c2101) AC vV ss ss)&&(X (Y AH) AG tO yB sv))&&(X (Y 0x49058e50d4cc30a4083873461842822011c0) uB uB wU sv))&&(X (Y 0x59459040e48d4cc4ca3481c6484302181180) uB uB v5 sv)))=true:=by decide +kernel
lemma MJ:(((((((X (Y AJ) AI wG uH ss)&&(X (Y tN) tL tG a3 a3))&&(X (Y AL) AK tG a3 a3))&&(X (Y vJ) vH uI a3 a3))&&((((X (Y AN) AM uI a3 a3)&&(X (Y wB) wA uI a3 a3))&&(X (Y 0x71a65871070f68c30a6893483873c6643602401280) AO uI a3 a3))&&(a8 uH b9 sJ)))&&((((a8 uH cP y4)&&(a8 uH cU uJ))&&(a6 uJ ss))&&(a8 uH cV AS)))&&((((a6 AS wU)&&(a8 uH cZ wQ))&&(a6 wQ v5))&&(a8 uH dg tU)))=true:=by decide +kernel
lemma MK:(((((((X (Y vJ) vZ vN sv uH)&&(X (Y 0x55254f54e4c9488346203202201380) xE tm uH ss))&&(X (Y vE) AV xN sv uH))&&(X (Y vE) vA vA uH sv))&&((((X (Y AY) AX vA uH sv)&&(X (Y vJ) wc wc uH sv))&&(X (Y A6) AZ xN uH uH))&&(X (Y Bd) Bc wc uH sv)))&&((((X (Y 0x71a59440e2482042431c1180) Be A7 uH uH)&&(a6 sJ uH))&&(a6 AS uH))&&(a6 tU uH)))&&((((X (Y 0x8e18e085f81e8dd8dc8578568118107ca7897485c7446144) Bm Bf uH uH)&&(X (Y Bn) Bm Bf ss ss))&&(X (Y 0x85f7de8dd8da8578547d17ce7897485c74462052431421c1180) Bo wi tq tM))&&(X (Y Bs) Br Bp tM tM)))=true:=by decide +kernel
lemma ML:(((((((X (Y 0x85f8de8dd8da7d965885168f84e78d34c7c97887474463456431421c1040) Bt wc tq ss)&&(X (Y 0x7de81d8dc79a7597587176546537928107ce78d74c5ca5084c7486144282701400) vs wG tq sv))&&(a6 vG tM))&&(X (Y 0x40e204243282) tE tE yK tM))&&((((a6 Bu yK)&&(a6 uU sv))&&(X (Y 0x6d871040f70e40c6ca609308404283102100) zE tE yK ss))&&(X (Y Bw) Bv zF tM yK)))&&((((X (Y 0x6d56946132072065434c2501500) Bx v4 tM v5)&&(a8 tM cY tU))&&(a8 tM dh vG))&&(a8 tM di Bu)))&&((((a8 tM b9 uU)&&(X (Y BF) BE By tq tM))&&(X (Y 0x8df7de7dd7588d77534d27918d07cf78e60d44c74a6496085c64c4483442340) BG tG tq ss))&&(X (Y 0x8e18df85e7977d58d45d385285184e38d7c97885c74461c5243142201180) BH wr a3 a3)))=true:=by decide +kernel
lemma MM:(((((((X (Y 0x75b6587556d465361150f60e34c4493083473454c31c21c1040) BJ vV tq ss)&&(X (Y 0x8de8dd7d97587d76528cf7ce78c7496486065c34c2480) BK tm tq ss))&&(X (Y 0x8e085f8d78d685185080a7c95c8447144) BQ BO a3 a3))&&(a6 xW tq))&&((((a8 tq dg BT)&&(a6 BT tM))&&(a6 wO tq))&&(a8 tq b9 sD)))&&((((a8 tq cW ti)&&(a8 tq cX uL))&&(X (Y tA) tw sV sx sD))&&(X (Y 0x8e27de75c6585d65d15d050e48d4cc144040) tw sV BW s3)))&&((((X (Y tA) tw sV BX s3)&&(X (Y tA) tw sV BY ti))&&(X (Y 0x7de65859050e48d4cc040) tw tw tz tv))&&(X (Y 0x8e275c75a5d65d445044e8058048c27c1780) tw sV tB sD)))=true:=by decide +kernel
lemma MN:(((((((X (Y 0x8a071a59440e8848027c1780) BZ tO uO sv)&&(X (Y 0x59440e88a8087c77862042821c1180) tu uB uO sv))&&(X (Y 0x89c7997d87d088f7ce70d34c7897086476063444031021c1040) B6 uI B7 uJ))&&(X (Y 0x89c6587d679361288f7ce78d70c6496085874c63444831021c0) B8 uI B7 uJ))&&((((X (Y 0x8a089e81c69879659489080e78d70c68a608587506404282481100) B9 sI uO uH)&&(X (Y 0x8a071a59440e884802780) Ca uQ B7 uU))&&(X (Y 0x81f7da81970e40d88c80a7c8707686404282101640) Cb sI uO uH))&&(X (Y 0x8a081f71a8998987d381251058e48d7cc6444c2340) Cc uQ uO sv)))&&((((X (Y 0x89e88e40d7c87874061c41021c1340) Cd sG yK sv)&&(a8 B7 b9 Ce))&&(a6 Ce sx))&&(a8 B7 cU Cf)))&&((((a6 Cf BW)&&(a8 B7 cV Cg))&&(a6 Cg BX))&&(a8 B7 cW Ch)))=true:=by decide +kernel
lemma MO:(((((((a6 Ch BY)&&(a8 B7 cY Ci))&&(a6 Ci tz))&&(a8 B7 cZ Cj))&&((((a6 Cj tv)&&(a8 B7 dg Ck))&&(a6 Ck tB))&&(a6 B7 uO)))&&((((a6 B7 yK)&&(X (Y 0x8df81e7dd75c7914508ca8087c7786144) wG sO BY ti))&&(X (Y 0x8e281f8d875088c34b64a8063856842017c0) Cp Cm BY BY))&&(X (Y 0x8e25d6450144) tu ta BX s3)))&&((((X (Y 0x8df8177d67d15d048e50d4cc8ca7888077c6445444302381340) uB ta BW s3)&&(X (Y Cq) AP sV sx sD))&&(X (Y 0x8e08df8de81d75c6587977d67d15d050e48d4cc8ca8087877c6144040) AP sV BW s3))&&(X (Y Cq) AP sV BX s3)))=true:=by decide +kernel
lemma MP:(((((((X (Y Cq) AP sV BY ti)&&(X (Y 0x7de65859050e48d4cc88a8087877c6040) AP tw y4 tv))&&(X (Y 0x88a8087c7786) AP tw Cr tv))&&(X (Y Ct) AP sV Cs sD))&&((((X (Y 0x51258e40d4cc4ca5083872063444c23411c0) uB uB yK sv)&&(X (Y wD) wC uI Cu uJ))&&(X (Y 0x65661370f64e60d58c30a4c94883442831021c0) Cv uI Cu uJ))&&(X (Y AL) AK tG yK ss)))&&((((X (Y 0x71a61661451271068e60d58c30a388507206184302481180) Cw sI Cu uU)&&(X (Y 0x71a59440e288284202180) Cx uQ Cu uU))&&(X (Y 0x71969038d70c30a388207686644302181640) Cy sI Cu uU))&&(X (Y 0x71a6584d251058e48d34c2882842021c0) Cz uQ yB sv)))&&((((X (Y 0x40e38d2882073861c41021c1340) CA sG yK sv)&&(a8 Cu b9 CB))&&(a6 CB sx))&&(a8 Cu cU CC)))=true:=by decide +kernel
lemma MQ:(((((((a6 CC BW)&&(a8 Cu cV CD))&&(a6 CD BX))&&(a8 Cu cW CE))&&((((a6 CE BY)&&(a8 Cu cY CF))&&(a6 CF y4))&&(a8 Cu cZ CG)))&&((((a6 CG Cr)&&(a8 Cu dg CH))&&(a6 CH Cs))&&(a6 Cu yK)))&&((((a6 Cu yB)&&(X (Y vt) vs sO sD sD))&&(X (Y 0x8df81e7dd75c7da7975d679461380b8ca8086875062c51448c27415c0) CN CK sx sD))&&(X (Y 0x64c407706204381680) wG wG tM sv)))=true:=by decide +kernel
lemma MR:(((((((X (Y CP) AP AP yK tM)&&(X (Y CR) CQ wi yK tM))&&(X (Y 0x8e085f7de8175d679145038d8ca8497c88077865c55c45434c2501480) Ao CS sx s3))&&(X (Y 0x8e18e085f81e7d75d67914508ca8498087c7786144) Ao CS BX s3))&&((((X (Y Bd) Bc wc yK ss)&&(X (Y 0x6587166946534d259050e4cd48c687386282701400) AI wG yK sv))&&(X (Y CV) By By yK tM))&&(X (Y zW) zV wr a3 a3)))&&((((X (Y 0x6586566134d270f64e60c30a5894c84832821c0) CW tm yK ss)&&(a8 yK cY CX))&&(a6 CX uH))&&(a8 yK cU BW)))&&((((a6 BW ss)&&(a8 yK cZ CY))&&(a6 CY yK))&&(a8 yK dg Bu)))=true:=by decide +kernel
lemma MS:(((((((a6 Bu tM)&&(a8 yK dh CZ))&&(a6 CZ yK))&&(a8 yK b9 sx))&&((((a8 yK cP Cu)&&(a8 yK cV BX))&&(a8 yK cW BY))&&(X (Y 0x8a081c85b89a79889685581479370a6c96886072042432821c11c0) C3 BL C4 C2)))&&((((X (Y 0x59488a8498087c72042432821c1) C5 BL C4 C2)&&(X (Y C7) C6 xN uO uH))&&(a6 C4 uO))&&(X (Y 0x8e28df7de79d7dc85b81a75989855451359248b4ca549508586144141100) Dd C8 De C4)))&&((((X (Y 0x8e28e18a08df8de79c7db89a8598187977d685581489359248b4ca549508587101140) Df C8 Dh C4)&&(X (Y xF) xE tm ss ss))&&(X (Y 0x8e18d585379244d2c7141) Dl Di ss ss))&&(X (Y Dn) Dm uI ss uH)))=true:=by decide +kernel
lemma MT:(((((((X (Y 0x89e89088e849788406204243102180) Do tm ss ss)&&(X (Y Dq) xC wZ ss ss))&&(a6 Dr ss))&&(X (Y 0x71a59559259058e40a489548286483402280) Ds vN Dr Dr))&&((((X (Y 0x85e89c89a71679559285084e789708586543482400) Dt vN Dr Dr)&&(X (Y DA) Du vN Dr Dr))&&(X (Y DI) DG C8 DH C4))&&(X (Y 0x8de79d81c85b7da89975859555459351248b4ca5495885077857c4843882801140) DJ C8 C2 C4)))&&((((X (Y DL) Bf Bf yB sv)&&(X (Y 0x59340d4ca549508287486101) zX wr a3 a3))&&(X (Y 0x59440e2042432821c1180) Ao Ao yB sv))&&(X (Y 0x38d2075845434c2501480) Ao Ao tM v5)))&&((((X (Y vz) vy tG DP DP)&&(X (Y zZ) zY tG DP DP))&&(X (Y DS) Ao Ao wU sv))&&(X (Y DS) Ao Ao yK v5)))=true:=by decide +kernel
lemma MU:(((((((X (Y 0x4d24d058e48d34c34a4c84864843421c0) DT tj a3 a3)&&(a8 a3 cY uH))&&(a8 a3 b9 sv))&&(a8 a3 cZ v5))&&((((a8 a3 cP yB)&&(a8 a3 dg tM))&&(a8 a3 cU ss))&&(a8 a3 dh DP)))&&((((a8 a3 cV wU)&&(a8 a3 di yK))&&(X (Y 0x65859050e48d4cc1c6040) AP AP v5 uH))&&(X (Y tN) tL tG DW DP)))&&((((X (Y vE) vA vA DP DW)&&(X (Y AY) AX vA DP DW))&&(X (Y Bw) Bv zF a3 a3))&&(X (Y 0x7166d56946131c6040) DX BL a3 a3)))=true:=by decide +kernel
lemma MV:(((((((X (Y 0x5934ca549508287101) EA v4 a3 a3)&&(X (Y 0x6da6d86956146d3689608487040) EB v4 a3 a3))&&(X (Y DL) Bf Bf yK tM))&&(X (Y vz) vy tG a3 a3))&&((((X (Y A6) AZ xN a3 a3)&&(X (Y CR) CQ wi a3 a3))&&(X (Y AH) AG tO a3 a3))&&(X (Y 0x65865659359265070f64e58d48c30a6095881c63444c34821c1040) EL Av a3 a3)))&&((((X (Y Bn) Bm Bf a3 a3)&&(X (Y EQ) zY tG wM vG))&&(X (Y zZ) zY tG CZ vG))&&(X (Y 0x8e189f8db89a8597d86155d451359251068f44e38d40c34b4ca6492c8347286) EU A7 wU uH)))&&((((X (Y Dq) xC wZ wU sv)&&(X (Y E8) E7 EV wU sv))&&(X (Y Fw) E9 tG DP DP))&&(X (Y 0x85e8d18ce84b8487834422c0) FB tm a3 a3)))=true:=by decide +kernel
lemma MW:(((((((a8 DP cY wy)&&(a8 DP cZ wM))&&(a8 DP di CZ))&&(a8 DP dj wO))&&((((a8 DP cU Dr)&&(a8 DP cV Dh))&&(a6 Dh wU))&&(a6 Dh DP)))&&((((X (Y wV) wL wG uH sv)&&(X (Y 0x8a18d179040f8cb88a2894068c44432c0) FH wW uJ uJ))&&(X (Y Fw) E9 tG uJ uJ))&&(X (Y FJ) FI Di uJ uJ)))&&((((X (Y wP) wN uI uJ uJ)&&(X (Y FL) FK uI uJ uJ))&&(X (Y zZ) zY tG Dr Dr))&&(X (Y xK) xJ tG ss ss)))=true:=by decide +kernel
lemma MX:(((((((X (Y 0x8e18d78d485184e7cb7c85c34422c1) FM vV ss ss)&&(a6 tk ss))&&(X (Y EQ) zY tG FN tk))&&(X (Y 0x8df7d77d38915908cf88e7cc58b40a5c95883874c64434022c1280) FO uI v5 ss))&&((((X (Y yU) yT uI ss ss)&&(X (Y 0x8df89e8dc89a7d97985d65935924d05ce4cd48c34b30a5884073864c44824412c0) wL wG ss sv))&&(X (Y 0x5d55d35d25d15d05ce40d44b48a4c95885472c65444c34824412c0) FP Av ss ss))&&(X (Y Fw) E9 tG ss ss)))&&((((X (Y xM) xL uI ss ss)&&(a8 ss cV FQ))&&(a6 FQ ss))&&(a8 ss cX FR)))&&((((a6 FR ss)&&(a8 ss dh Dr))&&(a8 ss cZ FN))&&(a6 FN ss)))=true:=by decide +kernel
lemma MY:(((((((a6 FN v5)&&(X (Y xD) xC wZ uH ss))&&(X (Y Fw) E9 tG uH uH))&&(X (Y EQ) zY tG AS sJ))&&((((X (Y FL) FK uI uH uH)&&(X (Y xM) xL uI uH uH))&&(X (Y FJ) FI Di uH ss))&&(a8 uH dh wy)))&&((((a8 uH di CX)&&(a8 uH dj xS))&&(X (Y F5) F4 uI a3 a3))&&(X (Y vE) AV xN a3 a3)))&&((((X (Y 0x8e28e189f8db89a8597d85d459248b4ca5492c85072861851c4243142201100) Gc F6 a3 a3)&&(a8 DP cP DH))&&(a6 DH DP))&&(a8 DP cX C4)))=true:=by decide +kernel
lemma MZ:(((((((a6 C4 DP)&&(a6 wM DP))&&(X (Y Gl) Gk Gd DP DP))&&(a6 wz sv))&&((((X (Y 0x8e18e08de8dd8dc85681579475245058b2ca549508486144) Gv Gr sv sv)&&(X (Y GB) GA xR uH uH))&&(X (Y 0x75c450144) GE zF sv sv))&&(X (Y 0x44d2c7141) GF sG sv sv)))&&((((X (Y 0x44d40c34b30a3882c7286141100) GG sG sv sv)&&(X (Y 0x75a74e68d60c2c7141) GH sG sv sv))&&(X (Y 0x71a40e2c5204243282180) GI GI yB sv))&&(X (Y GB) GA xR tM v5)))&&((((X (Y GB) GA xR ss ss)&&(X (Y GB) GA xR DP DP))&&(X (Y BF) BE By a3 a3))&&(X (Y yP) yO yL a3 a3)))=true:=by decide +kernel
lemma M0:(((((((X (Y zL) zK xN a3 a3)&&(X (Y 0x71a40e289283242180) GO vK a3 a3))&&(X (Y 0x8e18e08de8dd8dc85681579475258b2ca549508486144) GU EC DP DP))&&(X (Y 0x6584d259050e4cd48c1c6040) AI wG sv sv))&&((((X (Y 0x8e289e89d81c85b75a8d979889685581479375248b4ca5495882c75061851c4243282141200) Dd DG DW sv)&&(X (Y G0) GZ By yK tM))&&(X (Y 0x8608de8dd8dc71a85681579475245040e50b2ca549588486205144243282180) Gv Gr uO sv))&&(X (Y 0x88a849786) wW wW G2 tS)))&&((((X (Y 0x8e18d585379244d2c71c5243141180) Dl Di yH tW)&&(X (Y 0x85e85c89a85969879571461364a6c92886876861c4243102201200) Hd Ha He tW))&&(X (Y DA) Du vN uH uH))&&(X (Y 0x85e89c89a79885068f84e70c783702400) Hf vK uH sv)))&&((((X (Y 0x85e89c89a85084e789708406204243102180) Hk vN B7 uU)&&(X (Y 0x85e89c89a85084e783702400) Hf vK uO sv))&&(X (Y 0x85e8dd8da85184e783742440) Hl vK uO sv))&&(X (Y 0x8de75c85b8da89979885579475371248b4ca5492c82875061851c4243142101200) Hm F6 a3 a3)))=true:=by decide +kernel
lemma M1:(((((((X (Y Dn) Dm uI a3 a3)&&(X (Y 0x8de89d79c7588cf88e78d74c60b2ca7096082c73861c5283142101340) Hn uI a3 a3))&&(a8 uO b9 G2))&&(a8 uO cP yH))&&((((a8 uO cU FR)&&(a8 uO cW He))&&(a8 uO cY tz))&&(a6 tz uH)))&&((((a8 uO di B7)&&(X (Y 0x549508486) Hu vN a3 a3))&&(X (Y 0x8e18e08de8dd8dc71a85681579475245040e50b5495884862c4243202180) Hy Hv a3 a3))&&(X (Y 0x8df7dd79c81a75989844d34b30a3882c7406) HC Hz a3 a3)))&&((((X (Y 0x8e28a18a081e81d89c79b75a8d985889685581479375248b4ca5495885062c4283242201180) HD EV a3 a3)&&(X (Y 0x71a40e2882c5284243202180) HG HE a3 a3))&&(X (Y 0x75c59555451249149058b549508486144) HL Hv a3 a3))&&(X (Y 0x8e18608d585481379244d2c7141) HN wr a3 a3)))=true:=by decide +kernel
lemma M2:(((((((X (Y 0x8df7dd79c81a75989844d34b30a3882c7406141100) HS HO a3 a3)&&(X (Y 0x8a081e79d89c81a8d975889080e78d74c34b30a4082c73861c5184282141200) HT wG a3 a3))&&(X (Y 0x8e18a08db89a8598186156134d249151068f48d48c60b4ca649348607306185484603302) HU A7 a3 a3))&&(X (Y 0x8e285b81a8d989885581475371248b4ca5495082c7286144141100) HV F6 a3 a3))&&((((a8 a3 cW DW)&&(a8 a3 cX uO))&&(X (Y 0x75c75a5d65d445044e2892c42832421c1180) HZ Bp yB sv))&&(X (Y wn) wm wi uH uH)))&&((((X (Y yE) yD uI vI tS)&&(a6 yF yB))&&(X (Y 0x88a7c7786) yL yL He yF))&&(X (Y 0x8df7dd7d98917108cf88e7cc70b40a7497083876464434022c1280) Ib uI Ic uJ)))&&((((X (Y yS) yR yL DW yK)&&(X (Y 0x89e89d8dc7988cf88e78c70b74a7497086032c2280) Id tm DW ss))&&(X (Y yX) yW tm DW ss))&&(X (Y 0x8e27de79d7dc7d175064c8ca747446) Ie yL a3 a3)))=true:=by decide +kernel
lemma M3:(((((((X (Y yE) yD uI a3 a3)&&(X (Y 0x8de6518cf7ce74d78c789748646603442340) tp tm a3 a3))&&(a8 DW cP yF))&&(a8 DW cU vI))&&((((a8 DW cX He)&&(a8 DW cZ Ic))&&(X (Y 0x79c7d064c8ca447746) yY yY uH DW))&&(X (Y 0x7de8996587568d34d25d15904cd48c34b64a7c71c6) zC yY uH yB)))&&((((X (Y 0x85f7de89c89a7988566558545927d068f7ce50d70c783702581400) Ip vA uH sv)&&(X (Y 0x7de6585d159048d4cc1c6) Ih Ih v5 uH))&&(X (Y Iz) zC yY a3 a3))&&(X (Y 0x85f7de8dd8da8578547cb7c87837425c12c0) IA F6 a3 a3)))&&((((X (Y 0x8de79d75c85b8da89971885771685479375248b4ca5497487075065c35822c1280) IB F6 a3 a3)&&(X (Y 0x65570f58d30a6094872431c1180) IC xN a3 a3))&&(X (Y 0x8de79d7dc85b8997585d248b4ca5495872c6) IG ID a3 a3))&&(X (Y 0x75c75a5d65d42892c42832421c1180) IH EV a3 a3)))=true:=by decide +kernel
lemma M4:(((((((X (Y E8) E7 EV a3 a3)&&(X (Y 0x8e27de7dd79c85b8998d85d65935d25cb58a5494c7486) IM II a3 a3))&&(X (Y 0x85f7de8dd8da7988576558545d27d168f7ce50d74c7837425c1440) IQ vA DP DW))&&(X (Y Iz) zC yY DW DW))&&((((X (Y zL) zK xN DW uH)&&(X (Y zN) zM xN DW uH))&&(X (Y C7) C6 xN a3 a3))&&(X (Y 0x8df85e8dd7988576557528cf84d7cc7837415c0) IX xN a3 a3)))&&((((X (Y yC) yA tO yK tM)&&(X (Y 0x8987508cc34b64a7c6) yY yY yK DW))&&(X (Y wn) wm wi uO sv))&&(X (Y 0x7dd79c8d989834b30a447406) yY yY uO DW)))&&((((X (Y wn) wm wi a3 a3)&&(X (Y Jb) AX vA a3 a3))&&(X (Y 0x75c75a5d65d445044e2892c4283242180) Jc Hv a3 a3))&&(X (Y Jd) Ip vA a3 a3)))=true:=by decide +kernel
lemma M5:(((((((a8 a3 dj tq)&&(a6 wM v5))&&(X (Y AJ) AI wG tM sv))&&(X (Y Ji) vu DG tM tM))&&((((X (Y 0x8e18608df85e8dd8dc71a85785659480a7c97887475c62051442432821c1180) vu DG tq tM)&&(X (Y Ji) vu DG sv sv))&&(X (Y 0x8e18e07d78d68155d485384a8097c85c71c5144243282201) Jj BL Dh C2))&&(X (Y 0x8e085e8dd8dc85785680a7897485c6144) Jk EC DP DP)))&&((((X (Y 0x8dc85b81a7d87175d66d56946134d258b2ca5495084871c6144040) Jl EC DP DP)&&(X (Y 0x8e085f8dd8dc8598588167d575465258b2ca5495084871c6144040) Jm EC DP DP))&&(a8 DP dg vG))&&(a8 DP b9 C2)))&&((((a6 C2 sv)&&(X (Y Jr) Jq Jn DP DP))&&(X (Y 0x89f81d7dc85b79a7198d85d55545d351248b4ca5495c85067857c48438c2101800) Dd vu Js sD))&&(X (Y 0x8e289f89e81d79a7d98d88177967d48d344d38c34b30a4483877c57848c2801100) Jt sO Ju sD)))=true:=by decide +kernel
lemma M6:(((((((X (Y 0x89f7de81d7da8d97987918107ce38d8cc34b30a4483867c57848c2101800) Jv sO tk sD)&&(X (Y 0x8df81e7dd75c75a79145044e8ca8087c77868058048c27c1780) wG sO Cs sD))&&(X (Y AN) AM uI uU uJ))&&(X (Y vU) vT tE tM tM))&&((((X (Y 0x8e085f7de7d78168557d48d379249145044e38d4ca5495c85074867c57c48438c2801780) Ao CS Cs s3)&&(X (Y 0x8e18e085f81e7d75d65d479145044e8ca8498087c77868058048438c27c1780) Ao CS Ju s3))&&(X (Y Ct) AP sV Js ti))&&(X (Y 0x59259050e40d4cc4ca3883471c6504381200) uB uB tM sv)))&&((((X (Y 0x6d569465350f4c9348603302181) Jy vV tM ss)&&(X (Y 0x6586546134d268f64e60c5094c8486183302181180) Jz tm tM ss))&&(a8 tM cU tk))&&(a8 tM cZ JA)))&&((((a6 JA tM)&&(a8 tM cP Cs))&&(a8 tM cV Ju))&&(a8 tM cW Js)))=true:=by decide +kernel
lemma Na:(((((((X (Y JE) JD Bf a3 a3)&&(X (Y zD) zC yY v5 DW))&&(X (Y 0x85f7de89c89a8568547d07ce7897085874062042431021c1180) JF wi a3 a3))&&(X (Y Jb) AX vA DW DW))&&((((X (Y 0x8e085f7de7d78168557d48d379249145044e44d4ca5495c85074865055045434c25c1480) Ao CS s7 s3)&&(X (Y 0x8e18e085f81e7d68558148d379249145044d4ca5495085c7486144141) Ao CS Cr s3))&&(X (Y 0x8e27d77d68558148d379245044d144141) JJ CS tv s3))&&(X (Y 0x75a69965861174f44e64d68c6896486074463451433023813c0) JK uI sv ss)))&&((((X (Y 0x75c71a75070e68d64c2c72c6141140) JN sI sv sv)&&(a6 tT sv))&&(a8 sv cZ s7))&&(a8 sv dg uU)))&&((((X (Y 0x89f89e8dd89c7da79969869771665375259169058e4cd48c34b64a4c82c64457444822c1140) JQ Cm uH sv)&&(X (Y 0x8a189f85e89689485084e7c97885874062042431021c1180) JR wr uH uH))&&(X (Y 0x8e18df85e8d78d485184e7c97885c74462052431421c1180) BH wr uH uH))&&(X (Y 0x78f8894062c48c3440) wZ wZ uH ss)))=true:=by decide +kernel
lemma Nb:(((((((X (Y F5) F4 uI uH uH)&&(a8 uH cX tz))&&(X (Y 0x8e28a08dd89c81a7d975875769671465375040e40d58c34b64a7087075064057042821014c0) JU Cm v5 sv))&&(X (Y JV) JJ Ao a3 a3))&&((((X (Y 0x8df81e8178d68147d379259181040e48d7cc7ca7885c7446485144302181180) ta uB v5 sv)&&(X (Y 0x8e289f8de8978d67937d28cf88e7cd78c58b5ca5c95881c64c34822c1280) JW uI JX uJ))&&(X (Y 0x8a189f85e7967d589459385285084e38d7c97885874061c4243102201180) JR wr a3 a3))&&(a8 JX b9 JZ)))&&((((a6 JZ s7)&&(a8 JX cP J3))&&(a6 J3 Cr))&&(a8 JX cU J4)))&&((((a6 J4 ss)&&(a8 JX cX J5))&&(a6 J5 tv))&&(a8 JX cY J6)))=true:=by decide +kernel
lemma Nc:(((((((a6 J6 uH)&&(a8 JX dg J7))&&(a6 J7 Ju))&&(a8 JX dh J8))&&((((a6 J8 Dh)&&(a8 JX di J9))&&(a6 J9 BX))&&(a6 JX v5)))&&((((X (Y 0x8a08de7dd8da8197987977d65d48d38124d149050d5cc48b4ca2885c75061851c41022c1200) JQ CK FN sD)&&(X (Y 0x8df81e7d68148d379249145044d4ca5085c7486144141) uB ta Cr s3))&&(X (Y 0x81f89d7597588176968148d379248b60a7882c75c57448c21412c0) Kc CK s7 sD))&&(X (Y 0x5d159048e50d4cc2072065c55844c2481500) Kd Kd v5 uH)))&&((((X (Y 0x8e18608df85e8d67d579481385285185040d80a7c97885c7446144101) CS Ao a3 a3)&&(X (Y Kf) Cp Cm v5 sv))&&(X (Y Kg) Kc Cm v5 tM))&&(X (Y JV) JJ Ao uH uH)))=true:=by decide +kernel
lemma Nd:(((((((X (Y DI) JD Bf uH uH)&&(X (Y JE) JD Bf ss ss))&&(X (Y Ki) Kh wi sv sv))&&(X (Y 0x71a59440e88a8087c77862042821c1180) tw AP uO sv))&&((((X (Y 0x71a40e88a8087c77862042821c1180) Kj wG uO sv)&&(X (Y 0x8a07de71a6588168947937d289080e7cd78c58a5084c74862042821811c0) Kk wG uO sv))&&(X (Y G0) GZ By uO sv))&&(X (Y 0x89c7197987d67936527d088f7ce64d48c78a7096486075863444c34821c1040) Kl Av uO uH)))&&((((X (Y 0x8a189f85e89c89a85084e7c97887074062042431021c1180) Km wc uO sv)&&(X (Y 0x8a189f85e89c89a8568547c97887075862042431021c1180) Kn F6 uO sv))&&(X (Y 0x8a071a59440e884843802780) Ko Hv uO sv))&&(X (Y Ki) Kp wr a3 a3)))&&((((a6 G2 sv)&&(a8 uO cV Ks))&&(a6 Ks uO))&&(a6 He uO)))=true:=by decide +kernel
lemma Nf:(((((((a8 uO cZ tv)&&(a8 uO dg tB))&&(a8 uO dh C4))&&(X (Y 0x8e289d81c7da7598d889080e7cd74c34b30a4083872c61c5184282201140) Kw wG DW sv))&&((((X (Y AH) AG tO DW DW)&&(X (Y Jd) Ip vA DW DW))&&(X (Y 0x81f38d2075845434c2501480) JG JG wU sv))&&(X (Y 0x8a18608df8dc89b85a8197d85d248b4ca5495085872c6101140) Df DG sv sv)))&&((((X (Y 0x81f38d2075c55845434c2501) Kz Kz wU sv)&&(X (Y Kg) Kc Cm wU sv))&&(X (Y 0x8e081f81e7978d65d47d381281181040e38d7ca7885c74461c5144282201180) ta uB wU sv))&&(X (Y 0x8e289f8de8dd89a7d97985d65d35925d158e4cd48c34b30a2883874461c51841022012c0) KF KC wU sv)))&&((((X (Y 0x86085e8157948d385285184d8097885c7446141) KG wr a3 a3)&&(a8 wU cZ JX))&&(a8 wU b9 tW))&&(a6 tW wU)))=true:=by decide +kernel
lemma Ng:(((((((a8 wU cP KH)&&(a6 KH wU))&&(a8 wU cU FQ))&&(a8 wU cX Ks))&&((((a6 Ks wU)&&(a8 wU cY AS))&&(a8 wU dg Ju))&&(a8 wU dh Dh)))&&((((a8 wU di BX)&&(a8 wU dj s3))&&(X (Y CP) AP AP yB sv))&&(X (Y 0x71a40e2042821c1180) wG wG yB sv)))&&((((X (Y 0x71a6585944d259050e4cd48c2042821811c0) AI wG yB sv)&&(X (Y CV) By By yB sv))&&(X (Y 0x59440e2042821c1180) uB uB yB sv))&&(X (Y AL) AK tG yB uH)))=true:=by decide +kernel
lemma Nh:(((((((X (Y KL) Bc wc yB sv)&&(X (Y 0x71a5942882042431021c1180) KM F6 yB sv))&&(X (Y 0x71a59440e288284243202180) KN Hv yB sv))&&(a8 yB b9 tS))&&((((a8 yB cV KH)&&(a6 KH yB))&&(a8 yB cZ Cr))&&(a8 yB dg Cs)))&&((((a8 yB dh DH)&&(a8 yB di Cu))&&(X (Y 0x8df8d78d68147d379251181044d5cb7ca4482c7486485784302181) KT Kd sv uH))&&(X (Y 0x7577166d5694653) KZ Kz sv sv)))&&((((X (Y Bs) K0 tO sv sv)&&(X (Y 0x8e081f8de8dc81064c7ca447746205784381680) Ln Cm sv tM))&&(X (Y Jr) Jq Jn sv sv))&&(X (Y Gl) Gk Gd a3 a3)))=true:=by decide +kernel
lemma Ni:(((((((X (Y 0x7de8dd8996588d074e38c34b64a8087c71c6385684801200) Lz HO a3 a3)&&(X (Y 0x8e281e79d81c7d145064c8ca748447806805204381680) LA HO a3 a3))&&(X (Y 0x8e081f8de8dd8dc75a81181044e64c78b7ca2c8447746785784282401700) Ln Cm a3 a3))&&(X (Y Kf) Cp Cm a3 a3))&&((((X (Y 0x8a08df81e8dd89c81a7d979844d34b30a4084473861c51842822c1200) LB Cm a3 a3)&&(X (Y 0x7de6584d25d159050e4cd48c1c6040) LE Ls a3 a3))&&(X (Y 0x88a849808786) LG Gr a3 a3))&&(X (Y KL) Bc wc a3 a3)))&&((((X (Y DI) LN K9 a3 a3)&&(X (Y 0x8e18608df85e8dd8dc85185080a7c9788747446144) LO K9 a3 a3))&&(h7 sV 11 14 uL))&&(h7 vu 11 14 ti)))&&((((h7 ta 10 14 s3)&&(h7 ta 10 14 th))&&(h7 zO 12 14 zI))&&(h7 sV 11 14 sD)))=true:=by decide +kernel
lemma Nj:(((((((h7 Bm 12 14 tq)&&(h7 tw 11 14 B7))&&(h7 Cp 11 14 BY))&&(h7 tu 10 14 BX))&&((((h7 uB 10 14 BW)&&(h7 AP 11 14 Cu))&&(h7 CN 11 14 sx))&&(h7 Bf 12 14 yK)))&&((((h7 C8 11 14 C4)&&(h7 Dd 11 14 De))&&(h7 Df 11 14 Dh))&&(h7 DB 11 14 Dr)))&&((((h7 DG 11 14 DH)&&(h7 DJ 11 14 C2))&&(h7 tw 11 14 tB))&&(h7 Dd 11 14 Js)))=true:=by decide +kernel
lemma Nk:(((((((h7 Jt 10 14 Ju)&&(h7 Jv 10 14 tk))&&(h7 wG 10 14 Cs))&&(h7 wi 11 14 uU))&&((((h7 Bf 12 14 tM)&&(h7 tu 10 14 tv))&&(a6 Ic v5))&&(a6 Ic DW)))&&((((h7 JY 13 14 JX)&&(h7 JQ 11 14 FN))&&(h7 uB 10 14 Cr))&&(h7 Kc 11 14 s7)))&&((((h7 JJ 11 14 tz)&&(a6 LX uH))&&(h7 Ao 11 14 AS))&&(h7 Ao 11 14 uJ)))=true:=by decide +kernel
lemma Nl:((((h7 Ao 11 14 y4)&&((h7 Ao 11 14 sJ)&&(h7 Ao 11 14 uH)))&&((h7 JD 12 14 uO)&&(h7 JY 13 14 wU)))&&((h7 Ao 11 14 ss)&&(h7 Bf 12 14 yB)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nm:(((((((a5 sr 41155 4616 st 0 0 5 [] dk ss)&&(a5 sw sy sA sB 16 18 8 [] [(su,6)] sx))&&(a5 sG 25027 4100 sH 0 0 5 [] dk sv))&&(a5 sI 90579 5124 sK 16 18 8 [] [(sG,6)] sJ))&&((((a5 sO sP sQ sR sT sU 10 [] sS sD)&&(a5 sV sW sX sY 16 16 11 [] [(sO,11)] sD))&&(a5 sI 90579 5124 sK 16 17 7 [] [(sG,6)] s7))&&(a5 ta tb tc td tf tg 10 [] te s3)))&&((((a5 sV sW sX sY 16 16 11 [] [(ta,11)] s3)&&(a5 sw sy sA sB 16 18 8 [] [(su,6)] sJ))&&(a5 tj 82257 5124 st 0 0 5 [] dk a3))&&(a5 sw sy sA sB 16 17 7 [] [(tj,6)] tk)))&&((((a5 tm 49473 4620 tn 0 0 6 [] dk ss)&&(a5 sO sP sQ sR sT ts 10 [] tr ti))&&(a5 sV sW sX sY 16 16 11 [] [(sO,11)] ti))&&(a5 tw tx ty sY 16 16 11 [] [(tu,11)] tv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nn:(((((((a5 tE tF 1548 tn 0 0 5 [] dk ss)&&(a5 tG tH 5644 tI sT tK 8 [] tJ ss))&&(a5 tO tP tQ sR 16 16 9 [] [(tL,9)] tM))&&(a5 sI 90579 5124 sK 16 18 8 [] [(sG,6)] tS))&&((((a5 sI 90579 5124 sK 16 18 8 [] [(sG,6)] tU)&&(a5 uB uC uD td 16 16 9 [] [(sI,9)] tS))&&(a5 uB uC uD td 16 16 9 [cP] [(sI,9)] tT))&&(a5 uB uC uD td 16 16 9 [cU,cP] [(tV,9)] tW)))&&((((a5 uB uC uD td 16 16 9 [cV,cU,cP] [(sI,9)] sJ)&&(a5 uB uC uD td uF uG 9 [cY,cV,cU,cP] uE sv))&&(a5 uI 57795 4620 sB 16 17 8 [] [(tm,7)] uJ))&&(a5 sI 90579 5124 sK 16 16 6 [] [(sG,6)] uH)))&&((((a5 uQ uR uS sK 16 16 6 [] [(t4,6)] sv)&&(a5 sI 90579 5124 sK 16 16 6 [] [(sG,6)] sv))&&(a5 uQ uR uS sK 16 16 6 [] [(t4,6)] uU))&&(a5 sV sW sX sY uF vr 11 [dg,cZ,cY,cW,cV,cU,b9] vq uL)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma No:(((((((a5 vu vv vw vx 16 16 11 [] [(vs,11)] ti)&&(a5 vA vB vC vD 16 16 9 [] [(vy,9)] ss))&&(a5 uI 57795 4620 sB 16 17 8 [] [(tm,7)] tT))&&(a5 uI 57795 4620 sB 16 17 8 [] [(tm,7)] vF))&&((((a5 tm 49473 4620 tn 0 0 5 [] dk a3)&&(a5 uI 57795 4620 sB 16 18 8 [] [(tm,6)] vG))&&(a5 vK vL vM tn 0 0 6 [] dk sv))&&(a5 vN vO vQ vR 528 561 8 [] vS uJ)))&&((((a5 uI 57795 4620 sB 16 16 7 [] [(tm,7)] ss)&&(a5 vV vW vX tI 16 17 7 [] [(vT,6)] ss))&&(a5 vN vO vQ vR 16 16 6 [] [(tm,6)] a3))&&(a5 v4 v6 vX tn 0 0 5 [] dk v5)))&&((((a5 wc wd we wf 16 16 9 [] [(uI,9)] tT)&&(a5 wc wd we wf 16 16 9 [b9] [(uI,9)] vF))&&(a5 wc wd we wf 16 16 9 [cP,b9] [(vH,9)] vI))&&(a5 wc wd we wf 16 16 9 [cW,cP,b9] [(vN,9)] uJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Np:(((((((a5 wc wd we wf tf wh 9 [cY,cW,cP,b9] wg ss)&&(a5 wi wj wk vx 528 528 10 [] wl tM))&&(a5 tG tH 5644 tI 528 561 8 [] wo uH))&&(a5 uI 57795 4620 sB 16 16 7 [] [(tm,7)] uH))&&((((a5 wr wt wu wv 16912 18992 9 [] ww uH)&&(a5 uI 57795 4620 sB 16 17 8 [] [(tm,7)] wy))&&(a5 uI 57795 4620 sB 16 16 6 [] [(tm,6)] a3))&&(a5 wG wH wI sR 16 16 9 [] [(sI,9)] tS)))&&((((a5 wG wH wI sR 16 16 9 [cP] [(sI,9)] tT)&&(a5 wG wH wI sR 16 16 9 [cU,cP] [(vH,9)] wz))&&(a5 wG wH wI sR 16 16 9 [cW,cU,cP] [(sw,9)] sJ))&&(a5 wG wH wI sR uF wK 9 [cY,cW,cU,cP] wJ sv)))&&((((a5 uI 57795 4620 sB 16 18 8 [] [(tm,6)] wM)&&(a5 sI 90579 5124 sK 16 18 8 [] [(sG,6)] wQ))&&(a5 wr wt wu wv 16 16 9 [] [(vy,9)] ss))&&(a5 wG wH wI sR 16 17 8 [] [(sI,7)] ss)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nq:(((((((a5 wW wX wY vR 16 16 6 [] [(tC,6)] sv)&&(a5 wZ xA xB wf 16 17 8 [] [(wW,7)] sv))&&(a5 wr wt wu wv tf xI 8 [] xH a3))&&(a5 tG tH 5644 tI 16 16 6 [] [(tm,6)] a3))&&((((a5 xN xO xP tI 16 16 6 [] [(xE,6)] a3)&&(a5 xR xT xU xV 16 16 10 [] [(wx,10)] xS))&&(a5 xR xT xU xV 16 16 10 [cY] [(wL,10)] xW))&&(a5 xR xT xU xV 16 17 10 [cZ,cY] [(wN,9)] wO)))&&((((a5 xR xT xU xV 16 17 10 [dh,cZ,cY] [(wR,9)] wS)&&(a5 xR xT xU xV 16 16 10 [di,dh,cZ,cY] [(wx,10)] th))&&(a5 xR xT xU xV 16 16 10 [cU,di,dh,cZ,cY] [(wL,10)] s3))&&(a5 xR xT xU xV tf xY 10 [cV,cU,di,dh,cZ,cY] xX tq)))&&((((a5 tO tP tQ sR 16912 17968 9 [] x3 sv)&&(a5 uI 57795 4620 sB 16 17 8 [] [(tm,7)] wQ))&&(a5 yL yM yN tI 16 16 7 [] [(yJ,7)] yK))&&(a5 yL yM yN tI 16 16 6 [] [(yJ,6)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nr:(((((a5 yY yZ y3 wv 16 16 9 [] [(yD,9)] vF)&&(a5 yY yZ y3 wv 16 16 9 [cU] [(yD,9)] yF))&&(((a5 yY yZ y3 wv 16 16 9 [cW,cU] [(yG,9)] yH)&&(a5 yY yZ y3 wv 528 593 9 [cX,cW,cU] y5 y4))&&(a5 yY yZ y3 wv tf zB 9 [cY,cX,cW,cU] zA yB)))&&(((a5 tE tF 1548 tn 0 0 5 [] dk tM)&&(a5 zF zG vM tI 16 18 8 [] [(zE,6)] sx))&&(a5 xN xO xP tI 16 17 7 [] [(zJ,6)] s7)))&&(((a5 zO zP zQ zR zT zU 12 [] zS zI)&&(a5 Ao Ap Aq Ar At Au 11 [] As uH))&&(a5 Av Aw 5644 Ax sT Az 9 [] Ay ss)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ns:(((((((a5 Ao Ap Aq Ar AE AF 11 [] AD ss)&&(a5 AP AQ AR sY 16 16 10 [] [(tO,10)] sJ))&&(a5 AP AQ AR sY 16 16 10 [b9] [(AG,10)] y4))&&(a5 AP AQ AR sY 16 16 10 [cP,b9] [(uB,10)] uJ))&&((((a5 AP AQ AR sY 16 16 10 [cU,cP,b9] [(uB,10)] AS)&&(a5 AP AQ AR sY 16 16 10 [cV,cU,cP,b9] [(uB,10)] wQ))&&(a5 AP AQ AR sY 16 16 10 [cZ,cV,cU,cP,b9] [(tO,10)] tU))&&(a5 AP AQ AR sY uF AU 10 [dg,cZ,cV,cU,cP,b9] AT uH)))&&((((a5 vN vO vQ vR 16 16 7 [] [(tm,7)] uH)&&(a5 xN xO xP tI 16 16 7 [] [(xE,7)] uH))&&(a5 vA vB vC vD 16912 17968 9 [] AW sv))&&(a5 wc wd we wf 16 16 8 [] [(vH,8)] sv)))&&((((a5 A7 Ba Bb wf 16 16 8 [] [(AZ,8)] uH)&&(a5 Bf Bg Bh Bi 16 16 12 [] [(Ao,12)] sJ))&&(a5 Bf Bg Bh Bi 16 16 12 [b9] [(Ao,12)] y4))&&(a5 Bf Bg Bh Bi 16 16 12 [cP,b9] [(Ao,12)] uJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nt:(((((((a5 Bf Bg Bh Bi 16 16 12 [cU,cP,b9] [(Ao,12)] AS)&&(a5 Bf Bg Bh Bi 16 16 12 [cV,cU,cP,b9] [(Ao,12)] wQ))&&(a5 Bf Bg Bh Bi 16 16 12 [cZ,cV,cU,cP,b9] [(Ao,12)] tU))&&(a5 Bf Bg Bh Bi Bk Bl 12 [dg,cZ,cV,cU,cP,b9] Bj uH))&&((((a5 Bf Bg Bh Bi 16 16 12 [] [(Ao,12)] ss)&&(a5 Bp Bq vC xV 16 16 10 [] [(vA,10)] tM))&&(a5 tG tH 5644 tI 16 17 8 [] [(tm,7)] tU))&&(a5 tG tH 5644 tI 16 18 8 [] [(tE,6)] vG)))&&((((a5 tG tH 5644 tI 16 18 8 [] [(tE,6)] Bu)&&(a5 vN vO vQ vR 16 17 8 [] [(vK,7)] uU))&&(a5 zF zG vM tI 16 17 7 [] [(zE,6)] yK))&&(a5 sw sy sA sB 16 16 6 [] [(tj,6)] tM)))&&((((a5 vK vL vM tn 0 0 5 [] dk a3)&&(a5 By Bz BA wf 16 16 9 [] [(tG,9)] tU))&&(a5 By Bz BA wf 16 16 9 [cY] [(tG,9)] vG))&&(a5 By Bz BA wf 16 16 9 [dh,cY] [(tG,9)] Bu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nu:(((((a5 By Bz BA wf 16 16 9 [di,dh,cY] [(vN,9)] uU)&&(a5 By Bz BA wf BC BD 9 [b9,di,dh,cY] BB tM))&&(((a5 BL BM BN vR 16 16 6 [] [(uA,6)] a3)&&(a5 BO BP BN wv 16 16 7 [] [(BL,7)] a3))&&(a5 Bm BR BS Bi 16 17 12 [cU,cY] [(Bo,11)] xW)))&&(((a5 Bm BR BS Bi 16 17 12 [cZ,cU,cY] [(Br,11)] BT)&&(a5 Bm BR BS Bi 16 17 12 [dg,cZ,cU,cY] [(Bo,11)] wO))&&(a5 Bm BR BS Bi 16 16 12 [dh,dg,cZ,cU,cY] [(sV,12)] sD)))&&(((a5 Bm BR BS Bi 16 16 12 [b9,dh,dg,cZ,cU,cY] [(sV,12)] s3)&&(a5 Bm BR BS Bi 16 16 12 [cV,b9,dh,dg,cZ,cU,cY] [(sV,12)] ti))&&(a5 Bm BR BS Bi 16 16 12 [cW,cV,b9,dh,dg,cZ,cU,cY] [(sV,12)] uL)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nv:(a5 Bm BR BS Bi uF BV 12 [cX,cW,cV,b9,dh,dg,cZ,cU,cY] BU tq)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nw:(((a5 tw tx ty sY uF vr 11 [dg,cZ,cY,cW,cV,cU,b9] Cl B7)&&(a5 Cm Cn wI Co 16 16 11 [] [(wG,11)] BY))&&(a5 sI 90579 5124 sK 16 16 6 [] [(sG,6)] uU))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nx:((((((a5 AP AQ AR sY uF CJ 11 [dg,cZ,cY,cW,cV,cU,b9] CI Cu)&&(a5 CK CL CM Co 16 16 11 [] [(vs,11)] sD))&&(a5 AP AQ AR sY 528 528 10 [] CO tM))&&(((a5 CS CT CU Ar 16 16 11 [] [(ta,11)] s3)&&(a5 tO tP tQ sR 16 16 7 [] [(tL,7)] a3))&&(a5 Bf Bg Bh Bi 16 17 12 [cU,cY] [(AP,11)] CY)))&&(((a5 Bf Bg Bh Bi 16 17 12 [cZ,cU,cY] [(AP,11)] Bu)&&(a5 Bf Bg Bh Bi 16 17 12 [dg,cZ,cU,cY] [(CQ,11)] CZ))&&(a5 Bf Bg Bh Bi 16 16 12 [dh,dg,cZ,cU,cY] [(Ao,12)] sx)))&&(((a5 Bf Bg Bh Bi 16 16 12 [b9,dh,dg,cZ,cU,cY] [(AP,12)] Cu)&&(a5 Bf Bg Bh Bi 16 16 12 [cP,b9,dh,dg,cZ,cU,cY] [(Ao,12)] BX))&&(a5 Bf Bg Bh Bi 16 16 12 [cV,cP,b9,dh,dg,cZ,cU,cY] [(AP,12)] BY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ny:(a5 Bf Bg Bh Bi Bk C1 12 [cW,cV,cP,b9,dh,dg,cZ,cU,cY] C0 yK)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nz:(((((((a5 BL BM BN vR 16 18 8 [] [(uA,6)] C2)&&(a5 C8 Da Db vx 16912 20050 11 [] Dc C4))&&(a5 Di Dj Dk tI 16 16 7 [] [(xE,7)] ss))&&(a5 wZ xA xB wf sT tK 9 [] Dp ss))&&((((a5 vN vO vQ vR 16 17 8 [] [(tm,7)] Dr)&&(a5 DB DC DD vx sT DF 11 [] DE Dr))&&(a5 wi wj wk vx 16 16 10 [] [(vA,10)] sv))&&(a5 AP AQ AR sY 16 16 10 [] [(tO,10)] sv)))&&((((a5 Bf Bg Bh Bi 528 528 11 [] DK sv)&&(a5 Ao Ap Aq Ar DN DO 10 [] DM sv))&&(a5 Ao Ap Aq Ar 16 16 10 [] [(uB,10)] v5))&&(a5 tG tH 5644 tI 16 17 7 [] [(tm,6)] DP)))&&((((a5 Ao Ap Aq Ar BC DR 10 [] DQ DP)&&(a5 Ao Ap Aq Ar BC DV 10 [di,cV,dh,cU,dg,cP,cZ,b9,cY] DU a3))&&(a5 Bf Bg Bh Bi 16 16 11 [] [(Ao,11)] wU))&&(a5 Bf Bg Bh Bi 16 16 11 [] [(AP,11)] v5)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NA:(((((((a5 Bf Bg Bh Bi 16 16 11 [] [(wi,11)] tM)&&(a5 vA vB vC vD 16 16 8 [] [(tL,8)] DW))&&(a5 zF zG vM tI 16 16 6 [] [(vK,6)] a3))&&(a5 By Bz BA wf zT DZ 8 [] DY a3))&&((((a5 v4 v6 vX tn 0 0 4 [] dk a3)&&(a5 EC ED EE wf 16912 20081 8 [] EF DP))&&(a5 Bf Bg Bh Bi DN EH 11 [] EG DP))&&(a5 wc wd we wf 16 16 7 [] [(vN,7)] a3)))&&((((a5 vA vB vC vD 16 16 7 [] [(vy,7)] a3)&&(a5 A7 Ba Bb wf 528 528 7 [] EI a3))&&(a5 wi wj wk vx sT EK 9 [] EJ a3))&&(a5 uB uC uD td 16 17 7 [] [(tj,6)] a3)))&&((((a5 wG wH wI sR 16 16 7 [] [(vH,7)] a3)&&(a5 Av Aw 5644 Ax 16 16 7 [] [(tG,7)] a3))&&(a5 AP AQ AR sY zT EN 9 [] EM a3))&&(a5 Bf Bg Bh Bi tf EP 11 [di,dh,dg,cZ,cY,cV,cU,cP,b9] EO a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NB:(((((((a5 ER ES ET wf 16 16 9 [] [(zY,9)] ss)&&(a5 EV EW EX EY 528 528 8 [] EZ sv))&&(a5 Fx Fy Fz FA 16 16 8 [] [(E9,8)] DP))&&(a5 xR xT xU xV 16 16 10 [] [(wx,10)] wy))&&((((a5 xR xT xU xV 16 17 10 [cY] [(zY,9)] wM)&&(a5 xR xT xU xV 16 17 10 [cZ,cY] [(zY,9)] CZ))&&(a5 xR xT xU xV 16 17 10 [di,cZ,cY] [(wN,9)] wO))&&(a5 xR xT xU xV 16 16 10 [dj,di,cZ,cY] [(ER,10)] Dr)))&&((((a5 xR xT xU xV DN FD 10 [cU,dj,di,cZ,cY] FC Dh)&&(a5 xR xT xU xV tf FG 10 [cV,cU,dj,di,cZ,cY] FE DP))&&(a5 wW wX wY vR 16 17 8 [] [(tC,7)] uJ))&&(a5 tG tH 5644 tI 528 561 8 [] wo uJ)))&&((((a5 Di Dj Dk tI 16 17 8 [] [(xE,7)] uJ)&&(a5 tG tH 5644 tI 528 561 8 [] wo Dr))&&(a5 tG tH 5644 tI 16 17 8 [] [(tm,7)] tk))&&(a5 xR xT xU xV 16 17 11 [] [(ER,10)] vF)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NC:(((((((a5 xR xT xU xV 16 17 11 [cP] [(ER,10)] FQ)&&(a5 xR xT xU xV 16 17 11 [cV,cP] [(ER,10)] FR))&&(a5 xR xT xU xV tf FU 11 [cX,cV,cP] FT uJ))&&(a5 xR xT xU xV sT FW 11 [cY,cX,cV,cP] FV Dr))&&((((a5 xR xT xU xV sT FY 11 [dh,cY,cX,cV,cP] FX FN)&&(a5 xR xT xU xV BC F0 11 [cZ,dh,cY,cX,cV,cP] FZ ss))&&(a5 Fx Fy Fz FA 16 16 9 [] [(E9,9)] uH))&&(a5 tG tH 5644 tI 16 17 8 [] [(tm,7)] sJ)))&&((((a5 xR xT xU xV 16 17 11 [] [(wx,10)] wQ)&&(a5 xR xT xU xV 16 17 11 [cZ] [(wx,10)] wy))&&(a5 xR xT xU xV 16 17 11 [dh,cZ] [(xC,10)] CX))&&(a5 xR xT xU xV 16 17 11 [di,dh,cZ] [(wx,10)] xS)))&&((((a5 xR xT xU xV tf FU 11 [dj,di,dh,cZ] FT uJ)&&(a5 xR xT xU xV DN F2 11 [cU,dj,di,dh,cZ] F1 AS))&&(a5 xR xT xU xV BC F0 11 [cV,cU,dj,di,dh,cZ] F3 uH))&&(a5 wZ xA xB wf 16 16 7 [] [(F4,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ND:(((((((a5 F6 F7 Ga vD 528 528 7 [] Gb a3)&&(a5 Gd Gf Gg Gh 16 16 11 [] [(xR,11)] DH))&&(a5 Gd Gf Gg Gh 16 15 11 [cP] [(xR,12)] Dr))&&(a5 Gd Gf Gg Gh 16 16 11 [cU,cP] [(xR,11)] Dh))&&((((a5 Gd Gf Gg Gh 16 16 11 [cV,cU,cP] [(xR,11)] C4)&&(a5 Gd Gf Gg Gh 16 15 11 [cX,cV,cU,cP] [(xR,12)] wy))&&(a5 Gd Gf Gg Gh 16 16 11 [cY,cX,cV,cU,cP] [(xR,11)] wM))&&(a5 Gd Gf Gg Gh DN Gj 11 [cZ,cY,cX,cV,cU,cP] Gi DP)))&&((((a5 tG tH 5644 tI 16 18 8 [] [(tm,6)] tS)&&(a5 tG tH 5644 tI 16 17 8 [] [(tm,7)] tT))&&(a5 vN vO vQ vR 16 17 8 [] [(vK,7)] wz))&&(a5 zF zG vM tI 16 17 8 [] [(vK,7)] sJ)))&&((((a5 zF zG vM tI 16 16 7 [] [(vK,7)] sv)&&(a5 By Bz BA wf 16 16 9 [] [(tG,9)] tS))&&(a5 By Bz BA wf 16 16 9 [cP] [(tG,9)] tT))&&(a5 By Bz BA wf 16 16 9 [cU,cP] [(vN,9)] wz)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NE:(((((((a5 By Bz BA wf 16 16 9 [cW,cU,cP] [(zF,9)] sJ)&&(a5 By Bz BA wf BC Gn 9 [cY,cW,cU,cP] Gm sv))&&(a5 Go Gp Gq vx 16 16 10 [] [(By,10)] sv))&&(a5 Gr Gs Gu xV 16 16 10 [] [(By,10)] sv))&&((((a5 Gw Gx Gy Bi 528 528 11 [] Gz sv)&&(a5 Gw Gx Gy Bi 16 15 11 [] [(GA,12)] uH))&&(a5 GI GJ BA Ar tf GM 10 [] GK sv))&&(a5 Gw Gx Gy Bi 16 16 11 [] [(GI,11)] yB)))&&((((a5 GI GJ BA Ar 16 16 10 [] [(By,10)] tM)&&(a5 xR xT xU xV 16 16 10 [] [(wL,10)] v5))&&(a5 Gw Gx Gy Bi 528 528 11 [] GN tM))&&(a5 Gw Gx Gy Bi 16 16 12 [] [(GA,12)] ss)))&&((((a5 GP GQ GR vD DN GT 8 [] GS a3)&&(a5 Gw Gx Gy Bi DN EH 11 [] GV DP))&&(a5 F6 F7 Ga vD 16 16 8 [] [(AV,8)] sv))&&(a5 DG GW GX vx 16912 17968 10 [] GY sv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NF:(((((((a5 Gw Gx Gy Bi 16 16 11 [] [(Dd,11)] DW)&&(a5 Gw Gx Gy Bi 528 561 11 [] G1 yK))&&(a5 wW wX wY vR 16 18 8 [] [(tC,6)] tS))&&(a5 Di Dj Dk tI 16 18 8 [] [(xE,6)] tW))&&((((a5 Ha Hb Hc tI 16 19 8 [] [(v4,5)] tW)&&(a5 Hg Hh Hi vR 16 16 7 [] [(Hf,7)] uH))&&(a5 GP GQ GR vD 16912 17969 9 [] Hj uH))&&(a5 Ho Hp Hq vx 16 17 10 [] [(wW,9)] G2)))&&((((a5 Ho Hp Hq vx 16 17 10 [b9] [(Dl,9)] yH)&&(a5 Ho Hp Hq vx 16 16 10 [cP,b9] [(wZ,10)] FR))&&(a5 Ho Hp Hq vx 16 17 10 [cU,cP,b9] [(Hd,9)] He))&&(a5 Ho Hp Hq vx 16 16 10 [cW,cU,cP,b9] [(GP,10)] tz)))&&((((a5 Ho Hp Hq vx 16 17 10 [cY,cW,cU,cP,b9] [(Hk,9)] B7)&&(a5 Ho Hp Hq vx zT Hs 10 [di,cY,cW,cU,cP,b9] Hr uO))&&(a5 Gw Gx Gy Bi 528 528 11 [] Ht uO))&&(a5 Hv Hw Hx wv 16 16 7 [] [(Hu,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NH:(((((((a5 Hz HA yN sR 528 528 7 [] HB a3)&&(a5 EV EW EX EY 16 16 7 [] [(AV,7)] a3))&&(a5 HE HF vM Ax 16 16 7 [] [(zF,7)] a3))&&(a5 HH HI GR xV tf HK 9 [] HJ a3))&&((((a5 GI GJ BA Ar sT EK 9 [] HM a3)&&(a5 HO HP HQ sY 528 528 8 [] HR a3))&&(a5 Gw Gx Gy Bi At HX 11 [cX,di,cW,dh,cU,dg,cP,cY,b9] HW a3))&&(a5 Bp Bq vC xV 528 528 10 [] HY sv)))&&((((a5 zO zP zQ zR 16 16 11 [] [(HZ,11)] yB)&&(a5 wi wj wk vx 528 528 10 [] Ia uH))&&(a5 uI 57795 4620 sB 16 18 8 [] [(sG,6)] tS))&&(a5 yL yM yN tI 16 17 8 [] [(yJ,7)] yF)))&&((((a5 yY yZ y3 wv 16 16 9 [] [(yD,9)] yF)&&(a5 yY yZ y3 wv 16 16 9 [cP] [(yD,9)] vI))&&(a5 yY yZ y3 wv 16 16 9 [cU,cP] [(yL,9)] He))&&(a5 yY yZ y3 wv 16 16 9 [cX,cU,cP] [(Ib,9)] Ic)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NI:(((((((a5 yY yZ y3 wv zT Ig 9 [cZ,cX,cU,cP] If DW)&&(a5 Ih Ii Ij Ar 528 528 10 [] Ik uH))&&(a5 Il Im In Io 16 16 10 [] [(zC,10)] uH))&&(a5 Iq Ir Is vx 16 16 10 [] [(Ip,10)] uH))&&((((a5 zO zP zQ zR zT Iu 12 [] It uH)&&(a5 zO zP zQ zR 16 16 12 [] [(xR,12)] ss))&&(a5 zO zP zQ zR 16 16 11 [] [(Ih,11)] v5))&&(a5 xR xT xU xV DN Iw 10 [] Iv wU)))&&((((a5 zO zP zQ zR 16 16 11 [] [(xR,11)] wU)&&(a5 yY yZ y3 wv zT Iy 8 [] Ix a3))&&(a5 ID IE IF wf 16 16 7 [] [(IC,7)] a3))&&(a5 II IJ IK EY 528 528 7 [] IL a3)))&&((((a5 Il Im In Io uF IP 9 [] IN a3)&&(a5 IS IT IU vx 16 16 8 [] [(IG,8)] a3))&&(a5 zO zP zQ zR tf IW 11 [] IV DP))&&(a5 Il Im In Io tf IZ 10 [] IY DW)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NJ:(((((((a5 zO zP zQ zR 16 16 11 [] [(Il,11)] DW)&&(a5 Ih Ii Ij Ar 528 528 10 [] I9 yK))&&(a5 zO zP zQ zR 16 16 11 [] [(Ih,11)] yK))&&(a5 Ih Ii Ij Ar 16 16 10 [] [(yY,10)] uO))&&((((a5 zO zP zQ zR 528 528 11 [] Ja uO)&&(a5 zO zP zQ zR 16 16 11 [] [(wm,11)] tq))&&(a5 zO zP zQ zR uF Jf 11 [dj,cX,di,cW,dh,cV,cZ,cU,cY,cP] Je a3))&&(a5 Jg Jh vX tI 16 19 8 [] [(v4,5)] wy)))&&((((a5 Jg Jh vX tI 16 18 8 [] [(v4,6)] wM)&&(a5 DG GW GX vx 16 16 10 [] [(AI,10)] tM))&&(a5 Jn CL Jo Bi 16 18 11 [] [(Jg,9)] wy))&&(a5 Jn CL Jo Bi 16 18 11 [cY] [(Jg,9)] wM)))&&((((a5 Jn CL Jo Bi 16 16 11 [cZ,cY] [(vu,11)] vG)&&(a5 Jn CL Jo Bi 16 16 11 [dg,cZ,cY] [(vu,11)] wO))&&(a5 Jn CL Jo Bi 16 16 11 [dj,dg,cZ,cY] [(vu,11)] C2))&&(a5 Jn CL Jo Bi 16 18 11 [b9,dj,dg,cZ,cY] [(Jj,9)] Dh)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NK:(((((a5 Jn CL Jo Bi tf zB 11 [cV,b9,dj,dg,cZ,cY] Jp DP)&&(a5 vu vv vw vx 16 16 11 [] [(vs,11)] sD))&&(((a5 wi wj wk vx zT Jx 11 [] Jw uU)&&(a5 Bf Bg Bh Bi 16 17 12 [cU,cY] [(wi,11)] JA))&&(a5 Bf Bg Bh Bi 16 17 12 [cZ,cU,cY] [(wi,11)] vG)))&&((a5 Bf Bg Bh Bi 16 17 12 [dh,cZ,cU,cY] [(AP,11)] Bu)&&(a5 Bf Bg Bh Bi 16 16 12 [di,dh,cZ,cU,cY] [(wi,12)] uU)))&&(((a5 Bf Bg Bh Bi 16 16 12 [b9,di,dh,cZ,cU,cY] [(Ao,12)] Cs)&&(a5 Bf Bg Bh Bi 16 16 12 [cP,b9,di,dh,cZ,cU,cY] [(Ao,12)] Ju))&&(a5 Bf Bg Bh Bi 16 16 12 [cV,cP,b9,di,dh,cZ,cU,cY] [(AP,12)] Js)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NL:(a5 Bf Bg Bh Bi AE JC 12 [cW,cV,cP,b9,di,dh,cZ,cU,cY] JB tM)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NM:(((((((a5 JG JH JI Gh 16 16 12 [] [(Ao,12)] ss)&&(a5 JL JM 5124 vR 16 16 7 [] [(sI,7)] sv))&&(a5 Cm Cn wI Co 16 16 10 [] [(wG,10)] tS))&&(a5 Cm Cn wI Co 16 16 10 [cP] [(wG,10)] tT))&&((((a5 Cm Cn wI Co 16 16 10 [cU,cP] [(wG,10)] wz)&&(a5 Cm Cn wI Co 16 16 10 [cW,cU,cP] [(wG,10)] sJ))&&(a5 Cm Cn wI Co 16 16 10 [cY,cW,cU,cP] [(wG,10)] s7))&&(a5 Cm Cn wI Co 16 16 10 [cZ,cY,cW,cU,cP] [(wG,10)] uU)))&&((((a5 Cm Cn wI Co zT JP 10 [dg,cZ,cY,cW,cU,cP] JO sv)&&(a5 Gd Gf Gg Gh 16 16 12 [] [(xR,12)] y4))&&(a5 Gd Gf Gg Gh 16 16 12 [cP] [(xR,12)] uJ))&&(a5 Gd Gf Gg Gh 16 16 12 [cU,cP] [(xR,12)] AS)))&&((((a5 Gd Gf Gg Gh 16 16 12 [cV,cU,cP] [(xR,12)] tz)&&(a5 Gd Gf Gg Gh 16 16 12 [cX,cV,cU,cP] [(xR,12)] wQ))&&(a5 Gd Gf Gg Gh 16 16 12 [cZ,cX,cV,cU,cP] [(xR,12)] wy))&&(a5 Gd Gf Gg Gh BC JT 12 [dh,cZ,cX,cV,cU,cP] JS uH)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NN:(((((a5 JY J0 J1 J2 16 17 13 [] [(Ao,12)] JZ)&&(a5 JY J0 J1 J2 16 17 13 [b9] [(Ao,12)] J3))&&((a5 JY J0 J1 J2 16 16 13 [cP,b9] [(JG,13)] J4)&&(a5 JY J0 J1 J2 16 17 13 [cU,cP,b9] [(JJ,12)] J5)))&&((a5 JY J0 J1 J2 16 16 13 [cX,cU,cP,b9] [(Gd,13)] J6)&&(a5 JY J0 J1 J2 16 17 13 [cY,cX,cU,cP,b9] [(Ao,12)] J7)))&&((a5 JY J0 J1 J2 16 17 13 [dg,cY,cX,cU,cP,b9] [(Df,12)] J8)&&(a5 JY J0 J1 J2 16 17 13 [dh,dg,cY,cX,cU,cP,b9] [(Ao,12)] J9)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NO:(a5 JY J0 J1 J2 zT Kb 13 [di,dh,dg,cY,cX,cU,cP,b9] Ka JX)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NP:((((((a5 Kd Ke uD vD 16 16 10 [] [(uB,10)] uH)&&(a5 Cm Cn wI Co 16 16 10 [] [(wG,10)] tM))&&(a5 Il Im In Io 16 16 10 [] [(zC,10)] v5))&&(((a5 Av Aw 5644 Ax 16 16 9 [] [(tG,9)] uH)&&(a5 Hv Hw Hx wv 16 16 8 [] [(zF,8)] sv))&&(a5 JD Kq Kr Bi 16 17 12 [cY,cU] [(Kh,11)] G2)))&&(((a5 JD Kq Kr Bi 16 17 12 [b9,cY,cU] [(tw,11)] Ks)&&(a5 JD Kq Kr Bi 16 17 12 [cV,b9,cY,cU] [(tw,11)] He))&&(a5 JD Kq Kr Bi 16 16 12 [cW,cV,b9,cY,cU] [(tw,12)] tv)))&&(((a5 JD Kq Kr Bi 16 16 12 [cZ,cW,cV,b9,cY,cU] [(tw,12)] tB)&&(a5 JD Kq Kr Bi 16 16 12 [dg,cZ,cW,cV,b9,cY,cU] [(C8,12)] C4))&&(a5 JD Kq Kr Bi 16 16 12 [dh,dg,cZ,cW,cV,b9,cY,cU] [(tw,12)] B7)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NQ:(a5 JD Kq Kr Bi Ku Kv 12 [di,dh,dg,cZ,cW,cV,b9,cY,cU] Kt uO)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NR:((((((a5 Kx Ky y3 sY 16 16 10 [] [(yY,10)] DW)&&(a5 tO tP tQ sR 16 16 8 [] [(tL,8)] DW))&&(a5 JG JH JI Gh 16 16 11 [] [(Ao,11)] sv))&&((((a5 Kz KA KB Gh 16 16 11 [] [(Df,11)] sv)&&(a5 KC KD KE td 16 16 8 [] [(JK,8)] sv))&&(a5 JY J0 J1 J2 16 17 13 [cZ] [(JG,12)] tW))&&(a5 JY J0 J1 J2 16 17 13 [b9,cZ] [(JG,12)] KH)))&&(((a5 JY J0 J1 J2 16 16 13 [cP,b9,cZ] [(JG,13)] FQ)&&(a5 JY J0 J1 J2 16 17 13 [cU,cP,b9,cZ] [(JG,12)] Ks))&&(a5 JY J0 J1 J2 16 16 13 [cX,cU,cP,b9,cZ] [(Gd,13)] AS)))&&((((a5 JY J0 J1 J2 16 17 13 [cY,cX,cU,cP,b9,cZ] [(Ao,12)] Ju)&&(a5 JY J0 J1 J2 16 17 13 [dg,cY,cX,cU,cP,b9,cZ] [(Df,12)] Dh))&&(a5 JY J0 J1 J2 16 17 13 [dh,dg,cY,cX,cU,cP,b9,cZ] [(Ao,12)] BX))&&(a5 JY J0 J1 J2 16 17 13 [di,dh,dg,cY,cX,cU,cP,b9,cZ] [(CS,12)] s3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NS:(a5 JY J0 J1 J2 KJ KK 13 [dj,di,dh,dg,cY,cX,cU,cP,b9,cZ] KI wU)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NT:(((((((a5 Bf Bg Bh Bi 16 17 12 [cY,cU] [(wi,11)] tS)&&(a5 Bf Bg Bh Bi 16 17 12 [b9,cY,cU] [(AP,11)] KH))&&(a5 Bf Bg Bh Bi 16 17 12 [cV,b9,cY,cU] [(AP,11)] yF))&&(a5 Bf Bg Bh Bi 16 16 12 [cW,cV,b9,cY,cU] [(Ao,12)] Cr))&&((((a5 Bf Bg Bh Bi 16 16 12 [cZ,cW,cV,b9,cY,cU] [(Ao,12)] Cs)&&(a5 Bf Bg Bh Bi 16 16 12 [dg,cZ,cW,cV,b9,cY,cU] [(DG,12)] DH))&&(a5 Bf Bg Bh Bi 16 16 12 [dh,dg,cZ,cW,cV,b9,cY,cU] [(AP,12)] Cu))&&(a5 Bf Bg Bh Bi Bk KP 12 [di,dh,dg,cZ,cW,cV,b9,cY,cU] KO yB)))&&((((a5 KQ KR KS Co 16 16 10 [] [(uB,10)] sv)&&(a5 KU KV KW KX 528 528 11 [] KY sv))&&(a5 K1 K2 tQ Co 16 16 10 [] [(K0,10)] sv))&&(a5 K3 K4 AR KX 528 528 11 [] K5 sv)))&&((((a5 K6 K7 Gu K8 16 16 11 [] [(GI,11)] sv)&&(a5 K9 La Lb xV 528 528 10 [] Lc sv))&&(a5 Ld Lf Lg Bi 16 16 11 [] [(K9,11)] sv))&&(a5 Lh Li Lj zR 16 16 11 [] [(DG,11)] sv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NU:((((((a5 Lk Ll Lm K8 16 16 11 [] [(CS,11)] sv)&&(a5 Lo Lp Lq Gh 528 528 11 [] Lr sv))&&(a5 Jn CL Jo Bi 16 16 11 [] [(vu,11)] sv))&&(((a5 HO HP HQ sY 16 16 10 [] [(wG,10)] sv)&&(a5 Ls Lu Lv Lw 528 528 11 [] Lx sv))&&(a5 Gd Gf Gg Gh sT sU 10 [] Ly a3)))&&(((a5 Cm Cn wI Co 16 16 8 [] [(wG,8)] a3)&&(a5 Ls Lu Lv Lw uF LD 10 [] LC a3))&&(a5 Gr Gs Gu xV 528 528 9 [] LF a3)))&&(((a5 Ih Ii Ij Ar 528 528 9 [] LH a3)&&(a5 LI LJ LK vx 528 528 9 [] LL a3))&&(a5 K9 La Lb xV DN Iw 9 [] LM a3)))=true:=by decide +kernel
lemma dl:V sr ss 5:=b8 (G (G L6)) (G (G Mf)) a4 (G (G Nm))
lemma dm:V su sv 5:=Z (G (G My)) dl
lemma dn:V sw sx 8:=b8 (H (G L6)) (H (G Mf)) (I (b5 (H (G My)) dm) a4) (H (G Nm))
lemma dr:V sG sv 5:=b8 (F (G L6)) (F (G Mf)) a4 (F (G Nm))
lemma ds:V sI sJ 8:=b8 (E (G L6)) (E (G Mf)) (I (b5 (G (H My)) dr) a4) (E (G Nm))
lemma dv:V sO sD 10:=b8 (G (H L6)) (G (H Mf)) (b3 (Z (F (G My)) dn) (Z (E (G My)) dn) (Z (H (H My)) ds) (Z (F (H My)) ds) a4) (G (H Nm))
lemma dw:V sV sD 11:=b8 (H (H L6)) (H (H Mf)) (I dv a4) (H (H Nm))
lemma dC:V sI s7 7:=b8 (E (G L6)) (F (H Mf)) (I (b5 (E (F My)) dr) a4) (F (H Nm))
lemma dF:V ta s3 10:=b8 (F (H L6)) (E (H Mf)) (I (Z (E (H My)) ds) (I (Z (G (F My)) ds) (b3 (Z (H (F My)) ds) (Z (F (F My)) ds) (Z (G (E My)) dC) (Z (H (E My)) dC) a4))) (E (H Nm))
lemma dG:V sV s3 11:=b8 (H (H L6)) (G (F Mf)) (I dF a4) (G (F Nm))
lemma dM:V sw sJ 8:=b8 (H (G L6)) (H (G Mf)) (I (b5 (G (H My)) dm) a4) (H (F Nm))
lemma dQ:V tj a3 5:=b8 (E (H L6)) (H (F Mf)) a4 (F (F Nm))
lemma dT:V tm ss 6:=b8 (G (F L6)) (E (F Mf)) a4 (G (E Nm))
lemma dV:V sO ti 10:=b8 (G (H L6)) (G (E Mf)) (b3 (Z (E (E My)) dM) (Z (G (G Mz)) ds) (Z (H (G Mz)) (b8 (H (G L6)) (F (F Mf)) (I (b7 3835 dQ) a4) (E (F Nm)))) (b5 (E (G Mz)) (Z (F (G Mz)) dT)) a4) (H (E Nm))
lemma dW:V sV ti 11:=b8 (H (H L6)) (H (H Mf)) (I dV a4) (F (E Nm))
lemma dX:V tu tv 10:=Z (G (H Mz)) dF
lemma dY:V tw tv 11:=b8 (H (F L6)) (H (E Mf)) (I dX a4) (E (E Nm))
lemma ec:V tC ss 6:=Z (G (F Mz)) dT
lemma ed:V tE ss 5:=b8 (F (F L6)) (F (E Mf)) a4 (G (G Nn))
lemma ee:V tG ss 8:=b8 (E (F L6)) (E (E Mf)) (b3 dT ec ed (b7 4091 dQ) a4) (H (G Nn))
lemma ef:V tL tM 8:=Z (H (F Mz)) ee
lemma eg:V tO tM 9:=b8 (G (E L6)) (G (G Mg)) (I ef a4) (F (G Nn))
lemma ei:V sI tS 8:=b8 (E (G L6)) (E (G Mf)) (I (b5 (E (F Mz)) dr) a4) (E (G Nn))
lemma ej:V sI tT 8:=Z (G (E Mz)) ei
lemma ek:V sG tM 5:=Z (H (E Mz)) dr
lemma en:V tX sv 5:=Z (G (G MA)) dr
lemma er:V t4 sv 5:=Z (E (G MA)) dr
lemma et:V t7 a3 5:=Z (H (H MA)) dQ
lemma eu:V uA a3 5:=Z (F (H MA)) dQ
lemma ev:V uB sv 9:=j8 (c7 cP (E (H MA)) (c0 (a9 (H (E L6)) (H (G Mg))) (I ei a4) (H (H Nn))) (c7 cU (G (F MA)) (c0 (a9 (H (E L6)) (H (G Mg))) (I ej a4) (F (H Nn))) (c7 cV (H (F MA)) (c0 (a9 (H (E L6)) (F (G Mg))) (I (Z (E (E Mz)) (b8 (E (G L6)) (E (G Mf)) (I (b5 (F (E Mz)) ek) a4) (G (H Nn)))) a4) (E (H Nn))) (c7 cY (F (F MA)) (c0 (a9 (H (E L6)) (H (G Mg))) (I ds a4) (G (F Nn))) (c0 (a9 (H (E L6)) (E (G Mg))) (I dr (b3 en (Z (H (G MA)) dr) (Z (F (G MA)) dr) er (b3 (Z (G (H MA)) dr) (b7 4094 dQ) (b7 4094 et) (b7 4094 eu) a4))) (H (F Nn)))))))
lemma ew:V ta tq 9:=Z (E (F MA)) ev
lemma ex:V tm uH 6:=Z (G (E MA)) dT
lemma ey:V uI uJ 8:=b8 (F (E L6)) (G (H Mg)) (I (b5 (H (E MA)) ex) a4) (F (F Nn))
lemma eC:V sG uH 5:=Z (G (G MB)) dr
lemma eD:V sI uH 6:=b8 (E (G L6)) (H (H Mg)) (I eC a4) (E (F Nn))
lemma eF:V uQ sv 6:=b8 (E (E L6)) (F (H Mg)) (I er a4) (G (E Nn))
lemma eH:V sI sv 6:=b8 (E (G L6)) (H (H Mg)) (I dr a4) (H (E Nn))
lemma eK:V uQ uU 6:=b8 (E (E L6)) (F (H Mg)) (I (b5 (H (H MB)) (Z (G (H MB)) dr)) a4) (F (E Nn))
lemma eN:V sV uL 11:=j8 (c7 b9 (G (F MB)) (t5 [] (b5 (H (F MB)) dw)) (c7 cU (F (F MB)) (t5 [b9] (b5 (E (F MB)) (Z (F (E My)) dG))) (c7 cV (G (E MB)) (t5 [cU,b9] (b5 (H (E MB)) dG)) (c7 cW (F (E MB)) (t5 [cV,cU,b9] (b5 (E (E MB)) dW)) (c7 cY (G (G MC)) (t5 [cW,cV,cU,b9] (b5 (H (G MC)) (Z (H (H Mz)) dY))) (c7 cZ (F (G MC)) (t5 [cY,cW,cV,cU,b9] (b5 (E (G MC)) (Z (F (H Mz)) dY))) (c7 dg (G (H MC)) (t5 [cZ,cY,cW,cV,cU,b9] (b5 (H (H MC)) (Z (E (H Mz)) dw))) (c0 (a9 (H (H L6)) (E (H Mg))) (I (b5 (F (H MC)) (Z (F (F Mz)) eg)) (b3 (b5 (F (H MC)) ew) (Z (F (E MA)) ey) (Z (E (E MA)) ey) (b5 (E (H MC)) (Z (H (G MB)) eD)) (b3 (b5 (E (H MC)) (Z (F (G MB)) eF)) (b5 (F (H MC)) (Z (E (G MB)) eH)) (Z (F (H MB)) eK) (b5 (E (H MC)) (Z (E (H MB)) dr)) a4))) (E (E Nn))))))))))
lemma eR:V vy ss 8:=Z (F (F MC)) ee
lemma eT:V vA tM 9:=Z (E (F MC)) (b8 (H (G L9)) (H (F Mg)) (I eR a4) (H (G No)))
lemma eU:V uI tT 8:=b8 (F (E L6)) (G (H Mg)) (I (b5 (G (E MC)) dT) a4) (F (G No))
lemma eV:V uI vF 8:=b8 (F (E L6)) (G (H Mg)) (I (b5 (H (E MC)) dT) a4) (E (G No))
lemma eW:V tm a3 5:=b8 (G (F L6)) (F (F Mg)) a4 (G (H No))
lemma eZ:V vK sv 6:=b8 (F (G L9)) (G (E Mg)) a4 (F (H No))
lemma fa:V vK uH 6:=Z (E (E MC)) eZ
lemma fc:V uI ss 7:=b8 (F (E L6)) (F (E Mg)) (I dT a4) (G (F No))
lemma fe:V vV ss 7:=b8 (G (H L9)) (E (E Mg)) (I (Z (G (G MD)) ed) a4) (H (F No))
lemma fg:V vN a3 6:=b8 (E (G L9)) (G (G Mh)) (I eW a4) (F (F No))
lemma fj:V v4 v5 5:=b8 (H (H L9)) (H (G Mh)) a4 (E (F No))
lemma fl:V wc ss 9:=j8 (c7 b9 (G (H MD)) (c0 (a9 (F (H L9)) (F (G Mh))) (I eU a4) (G (E No))) (c7 cP (H (H MD)) (c0 (a9 (F (H L9)) (F (G Mh))) (I eV a4) (H (E No))) (c7 cW (F (H MD)) (c0 (a9 (F (H L9)) (E (G Mh))) (I (Z (F (E MC)) (b8 (F (E L6)) (E (F Mg)) (I (b7 3327 eW) a4) (H (H No)))) a4) (F (E No))) (c7 cY (E (H MD)) (c0 (a9 (F (H L9)) (G (H Mh))) (I (b8 (E (G L9)) (H (E Mg)) (I (b5 (H (E MA)) ex) (I (b5 (H (E MA)) fa) a4)) (E (H No))) a4) (E (E No))) (c0 (a9 (F (H L9)) (H (H Mh))) (I fc (I (Z (H (G MD)) fe) (b3 dT (b7 4091 (Z (F (G MD)) fg)) dl (Z (E (G MD)) fj) a4))) (G (G Np)))))))
lemma fm:V wc tM 9:=Z (G (F MD)) fl
lemma fo:V wi tM 10:=b8 (E (H L9)) (F (H Mh)) (I eT (I fm a4)) (H (G Np))
lemma fp:V wm tq 10:=Z (H (F MD)) fo
lemma fq:V tC uH 6:=Z (F (F MD)) dT
lemma fr:V tG uH 8:=b8 (E (F L6)) (E (H Mh)) (I ex (I fq a4)) (F (G Np))
lemma fs:V vy uH 8:=Z (E (F MD)) fr
lemma ft:V uI uH 7:=b8 (F (E L6)) (F (E Mg)) (I ex a4) (E (G Np))
lemma fu:V wp uH 7:=Z (G (E MD)) ft
lemma fv:V wr uH 9:=b8 (G (F L9)) (G (F Mh)) (I fs (I fu (I ex a4))) (G (H Np))
lemma fw:V wx uH 9:=Z (H (E MD)) fv
lemma fz:V vH sv 7:=Z (G (G ME)) ft
lemma fB:V wA sv 7:=Z (H (G ME)) fc
lemma fC:V uI a3 6:=b8 (F (E L6)) (H (F Mh)) (I eW a4) (F (H Np))
lemma fD:V wC a3 6:=Z (F (G ME)) fC
lemma fE:V wE a3 5:=Z (E (G ME)) dQ
lemma fG:V wG sv 9:=j8 (c7 cP (E (H MA)) (c0 (a9 (H (F L9)) (F (F Mh))) (I ei a4) (E (H Np))) (c7 cU (G (F MA)) (c0 (a9 (H (F L9)) (F (F Mh))) (I ej a4) (G (F Np))) (c7 cW (H (H ME)) (c0 (a9 (H (F L9)) (E (F Mh))) (I (Z (E (E MD)) (b8 (F (E L6)) (G (H Mg)) (I (b5 (F (E MD)) ex) a4) (H (H Np)))) a4) (H (F Np))) (c7 cY (F (F MA)) (c0 (a9 (H (F L9)) (G (E Mh))) (I dM a4) (F (F Np))) (c0 (a9 (H (F L9)) (H (E Mh))) (I fz (b3 fB (b7 4094 fD) dr en (b3 dm (b7 4094 dQ) (b7 4094 fE) (b7 4094 (Z (G (H ME)) dQ)) a4))) (E (F Np)))))))
lemma fH:V wL v5 9:=Z (F (H ME)) fG
lemma fJ:V wN wO 8:=Z (E (H ME)) (b8 (F (E L6)) (E (F Mg)) (I (b7 3455 eW) a4) (G (E Np)))
lemma fP:V wL wU 9:=Z (E (F ME)) fG
lemma fQ:V sI ss 6:=Z (G (E ME)) eH
lemma fR:V wG ss 8:=b8 (H (F L9)) (E (E Mh)) (I fQ a4) (E (E Np))
lemma fT:V tC a3 5:=Z (F (E ME)) eW
lemma fV:V wZ sv 8:=b8 (E (F L9)) (H (G Mi)) (I (b8 (F (F L9)) (G (G Mi)) (I (b7 4094 fT) a4) (G (G Nq))) a4) (H (G Nq))
lemma fX:V wp a3 6:=Z (G (G MF)) fC
lemma fY:V xE a3 5:=Z (H (G MF)) eW
lemma fZ:V xG a3 5:=Z (F (G MF)) eW
lemma f0:V wr a3 8:=b8 (G (F L9)) (F (G Mi)) (I fC (I fX (b3 eW fY fZ et a4))) (F (G Nq))
lemma f1:V wx a3 8:=Z (E (G MF)) f0
lemma f2:V tG a3 6:=b8 (E (F L6)) (E (G Mi)) (I eW a4) (E (G Nq))
lemma gc:V xN a3 6:=b8 (G (E L9)) (G (H Mi)) (I fY a4) (G (H Nq))
lemma gf:V xQ a3 6:=Z (F (H MF)) gc
lemma gh:V tL sv 8:=Z (H (G MG)) fr
lemma gi:V xZ sv 7:=Z (F (G MG)) fc
lemma gj:V tO sv 9:=b8 (G (E L6)) (F (F Mi)) (I gh (I fB (I gi a4))) (G (E Nq))
lemma gm:V yD yF 8:=Z (H (H MG)) eU
lemma gr:V yL yK 7:=b8 (F (E L9)) (E (F Mi)) (I (Z (E (H MG)) dT) a4) (F (E Nq))
lemma gu:V yO uH 7:=Z (G (F MG)) gr
lemma gv:V yJ yB 6:=Z (H (F MG)) dT
lemma gw:V yJ a3 5:=Z (F (F MG)) eW
lemma gx:V yL a3 6:=b8 (F (E L9)) (G (E Mi)) (I gw a4) (E (E Nq))
lemma gy:V yR a3 6:=Z (E (F MG)) gx
lemma gz:V yG a3 6:=Z (G (E MG)) fC
lemma gA:V yT a3 6:=Z (H (E MG)) fC
lemma gB:V yV a3 5:=Z (F (E MG)) eW
lemma gD:V yY yB 9:=j8 (c7 cU (G (G MH)) (c0 (a9 (E (E L9)) (H (E Mi))) (I (Z (G (H MG)) eV) a4) (O (G Nr))) (c7 cW (H (G MH)) (c0 (a9 (E (E L9)) (H (E Mi))) (I gm a4) (N (G Nr))) (c7 cX (F (G MH)) (c0 (a9 (E (E L9)) (F (E Mi))) (I (Z (F (H MG)) (b8 (F (E L6)) (G (H Mg)) (I (b5 (G (F ME)) ex) a4) (H (E Nq)))) a4) (O (O (H Nr)))) (c7 cY (E (G MH)) (c0 (a9 (E (E L9)) (E (E Mi))) (I (b5 (G (H MH)) gu) (I (b5 (H (H MH)) gv) a4)) (N (O (H Nr)))) (c0 (a9 (E (E L9)) (G (G Mj))) (I gv (I (b7 4093 gy) (b3 (b7 4093 gz) (b7 4093 gA) (b7 4093 gB) (b7 4093 (Z (E (E MG)) eW)) a4))) (N (H Nr)))))))
lemma gF:V tE tM 5:=b8 (F (F L6)) (F (E Mf)) a4 (O (O (F Nr)))
lemma gK:V xN s7 7:=b8 (G (E L9)) (F (G Mj)) (I (b5 (E (F My)) (Z (H (F MH)) fj)) a4) (N (F Nr))
lemma gO:V zV uH 9:=Z (F (E MH)) fv
lemma gQ:V uB uH 9:=Z (G (G MI)) ev
lemma gR:V zY uH 8:=Z (H (G MI)) fr
lemma gS:V Ai uH 7:=Z (F (G MI)) ft
lemma gW:V Ao uH 11:=b8 (F (G Ma)) (G (H Mj)) (I fv (b3 gO (Z (E (E MH)) fv) gQ fr (b3 fs gR ft gS (b3 fu (Z (E (G MI)) ft) (Z (G (H MI)) ft) (Z (H (H MI)) ft) a4)))) (N (O (E Nr)))
lemma gX:V uB ss 9:=Z (F (H MI)) ev
lemma gY:V Ai ss 7:=Z (E (H MI)) fc
lemma gZ:V Av ss 9:=b8 (E (G Ma)) (H (H Mj)) (b3 ee fc gY fQ a4) (N (E Nr))
lemma hI:V zY ss 8:=Z (F (F MI)) ee
lemma hU:V Ao ss 11:=b8 (F (G Ma)) (F (H Mj)) (b3 gX gZ (Z (G (F MI)) gZ) (Z (H (F MI)) gZ) (b3 ee eR hI fc (b3 gY (Z (E (F MI)) fc) fe (Z (G (E MI)) fe) a4))) (G (G Ns))
lemma hW:V uB wU 9:=Z (F (E MI)) ev
lemma hX:V uB v5 9:=Z (E (E MI)) ev
lemma hY:V AI uH 8:=Z (G (G MJ)) fR
lemma hZ:V tL a3 6:=Z (H (G MJ)) f2
lemma ib:V vH a3 6:=Z (E (G MJ)) fC
lemma ic:V AM a3 6:=Z (G (H MJ)) fC
lemma ig:V AO a3 6:=Z (F (H MJ)) fC
lemma ii:V AP uH 10:=j8 (c7 b9 (E (H MJ)) (c0 (a9 (G (H Ma)) (E (H Mj))) (I (b5 (G (H My)) gj) a4) (H (G Ns))) (c7 cP (G (F MJ)) (c0 (a9 (G (H Ma)) (G (F Mj))) (I (b5 (H (H MH)) (Z (H (E MI)) gj)) a4) (F (G Ns))) (c7 cU (H (F MJ)) (c0 (a9 (G (H Ma)) (H (F Mj))) (I (b5 (F (F MJ)) gX) a4) (E (G Ns))) (c7 cV (E (F MJ)) (c0 (a9 (G (H Ma)) (H (F Mj))) (I (b5 (G (E MJ)) hW) a4) (G (H Ns))) (c7 cZ (H (E MJ)) (c0 (a9 (G (H Ma)) (H (F Mj))) (I (b5 (F (E MJ)) hX) a4) (H (H Ns))) (c7 dg (E (E MJ)) (c0 (a9 (G (H Ma)) (E (H Mj))) (I (b5 (F (E Mz)) eg) a4) (F (H Ns))) (c0 (a9 (G (H Ma)) (F (F Mj))) (I gQ (b3 hY (b7 4031 hZ) (b7 4031 (Z (F (G MJ)) f2)) (b7 4031 ib) (b3 (b7 4031 ic) (b7 4031 fD) (b7 4031 (Z (H (H MJ)) fC)) (b7 4031 ig) a4))) (E (H Ns)))))))))
lemma ij:V vN uH 7:=b8 (E (G L9)) (E (F Mj)) (I ex a4) (G (F Ns))
lemma il:V xE uH 6:=Z (H (G MK)) dT
lemma im:V xN uH 7:=b8 (G (E L9)) (G (E Mj)) (I il a4) (H (F Ns))
lemma io:V AV sv 7:=Z (F (G MK)) im
lemma ip:V vA sv 9:=b8 (H (G L9)) (H (E Mj)) (I gh (I (Z (G (G MK)) ij) (I io a4))) (F (F Ns))
lemma iq:V vA uH 9:=Z (E (G MK)) ip
lemma ir:V AX uH 9:=Z (G (H MK)) ip
lemma it:V wc sv 8:=b8 (F (H L9)) (F (E Mj)) (I fz a4) (E (F Ns))
lemma iw:V A7 uH 8:=b8 (H (H Ma)) (E (E Mj)) (I (Z (F (H MK)) im) a4) (G (E Ns))
lemma iz:V Bf uH 12:=j8 (c7 b9 (E (H MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (H (F MK)) gW) a4) (H (E Ns))) (c7 cP (G (F MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (G (H MH)) gW) a4) (F (E Ns))) (c7 cU (H (F MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (F (F MJ)) hU) a4) (E (E Ns))) (c7 cV (E (F MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (F (F MK)) gW) a4) (G (G Nt))) (c7 cZ (H (E MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (G (F ME)) gW) a4) (H (G Nt))) (c7 dg (E (E MJ)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (b5 (E (F MK)) gW) a4) (F (G Nt))) (c0 (a9 (F (H Ma)) (H (G Mk))) (I gW (I ii (b3 iq ir fr (Z (H (H MK)) it) (b3 iw (Z (E (H MK)) it) (Z (G (F MK)) iw) hY a4)))) (E (G Nt)))))))))
lemma iA:V Bm uH 12:=Z (G (E MK)) iz
lemma iB:V Bf ss 12:=b8 (F (H Ma)) (G (G Mk)) (I hU a4) (G (H Nt))
lemma iD:V Bo tq 10:=Z (F (E MK)) fo
lemma iM:V tG vG 8:=b8 (E (F L6)) (G (H Mk)) (I (b5 (F (G ML)) gF) a4) (E (H Nt))
lemma iP:V vN uU 8:=b8 (E (G L9)) (H (H Mk)) (I (b5 (H (H ML)) eZ) a4) (H (F Nt))
lemma iR:V zF yK 7:=b8 (G (G Ma)) (F (H Mk)) (I (Z (F (H ML)) ed) a4) (F (F Nt))
lemma iS:V Bv tM 7:=Z (E (H ML)) iR
lemma iV:V vK a3 5:=b8 (F (G L9)) (G (F Mk)) a4 (G (E Nt))
lemma iW:V By tM 9:=j8 (c7 cY (H (F ML)) (c0 (a9 (G (F Ma)) (H (F Mk))) (I (b8 (E (F L6)) (E (G Mk)) (I (b5 (E (F MK)) ex) a4) (F (H Nt))) a4) (H (E Nt))) (c7 dh (F (F ML)) (c0 (a9 (G (F Ma)) (H (F Mk))) (I iM a4) (F (E Nt))) (c7 di (E (F ML)) (c0 (a9 (G (F Ma)) (H (F Mk))) (I (b8 (E (F L6)) (G (H Mk)) (I (b5 (G (H ML)) (Z (E (G ML)) gF)) a4) (G (F Nt))) a4) (E (E Nt))) (c7 b9 (G (E ML)) (c0 (a9 (G (F Ma)) (F (F Mk))) (I iP a4) (O (G Nu))) (c0 (a9 (G (F Ma)) (E (F Mk))) (b3 iS (b8 (H (G L6)) (E (H Mk)) (I (b7 3839 dQ) a4) (E (F Nt))) gF (Z (G (F ML)) fj) (b3 (b7 3839 eW) (b7 3839 dQ) (b7 3839 fE) (b7 3839 iV) a4)) (N (G Nu)))))))
lemma iZ:V BH a3 8:=Z (E (E ML)) f0
lemma jc:V BL a3 6:=b8 (H (F Ma)) (G (E Mk)) (I eu a4) (O (O (H Nu)))
lemma jd:V BO a3 7:=b8 (F (F Ma)) (H (E Mk)) (I jc a4) (N (O (H Nu)))
lemma jl:V tw tB 11:=Z (E (E MM)) dw
lemma jm:V BZ uO 9:=Z (G (G MN)) gj
lemma jn:V tu uO 9:=Z (H (G MN)) ev
lemma jv:V tw B7 11:=j8 (c7 b9 (H (F MN)) (t5 [] (b5 (F (F MN)) (Z (F (F MM)) dw))) (c7 cU (E (F MN)) (t5 [b9] (b5 (G (E MN)) (Z (E (F MM)) dG))) (c7 cV (H (E MN)) (t5 [cU,b9] (b5 (F (E MN)) (Z (G (E MM)) dG))) (c7 cW (E (E MN)) (t5 [cV,cU,b9] (b5 (G (G MO)) (Z (H (E MM)) dW))) (c7 cY (H (G MO)) (t5 [cW,cV,cU,b9] (b5 (F (G MO)) (Z (F (E MM)) dY))) (c7 cZ (E (G MO)) (t5 [cY,cW,cV,cU,b9] (b5 (G (H MO)) dY)) (c7 dg (H (H MO)) (t5 [cZ,cY,cW,cV,cU,b9] (b5 (F (H MO)) jl)) (c0 (a9 (H (F L6)) (F (G Ml))) (I (b5 (E (H MO)) jm) (b3 (b5 (E (H MO)) jn) (Z (F (G MN)) ey) (Z (E (G MN)) ey) (b5 (E (H MO)) (Z (G (H MN)) eD)) (b3 (Z (H (H MN)) eK) (b5 (E (H MO)) (Z (F (H MN)) eD)) (b5 (E (H MO)) (Z (E (H MN)) eF)) (b5 (G (F MO)) (Z (G (F MN)) dr)) a4))) (O (O Nw))))))))))
lemma jE:V AP BY 11:=Z (G (G MP)) dW
lemma jI:V uB yK 9:=Z (G (H MP)) ev
lemma jL:V AK yK 8:=Z (E (H MP)) ee
lemma jM:V sI uU 6:=b8 (E (G L6)) (H (H Mg)) (I (b5 (H (H MB)) ek) a4) (N Nw)
lemma jS:V AP Cu 11:=j8 (c7 b9 (H (E MP)) (t5 [] (b5 (F (E MP)) (Z (H (E MO)) dw))) (c7 cU (E (E MP)) (t5 [b9] (b5 (G (G MQ)) (Z (F (E MO)) dG))) (c7 cV (H (G MQ)) (t5 [cU,b9] (b5 (F (G MQ)) (Z (E (E MO)) dG))) (c7 cW (E (G MQ)) (t5 [cV,cU,b9] (b5 (G (H MQ)) jE)) (c7 cY (H (H MQ)) (t5 [cW,cV,cU,b9] (b5 (F (H MQ)) (Z (H (G MP)) dY))) (c7 cZ (E (H MQ)) (t5 [cY,cW,cV,cU,b9] (b5 (G (F MQ)) (Z (F (G MP)) dY))) (c7 dg (H (F MQ)) (t5 [cZ,cY,cW,cV,cU,b9] (b5 (F (F MQ)) (Z (E (G MP)) dw))) (c0 (a9 (G (H Ma)) (G (H Ml))) (I (b5 (E (F MQ)) jI) (b3 (Z (H (H MP)) ey) (Z (F (H MP)) ey) (b5 (E (F MQ)) jL) (Z (G (F MP)) jM) (b3 (Z (H (F MP)) eK) (Z (F (F MP)) jM) (b5 (G (E MQ)) (Z (E (F MP)) eF)) (b5 (E (F MQ)) (Z (G (E MP)) dr)) a4))) (O (O (G Nx)))))))))))
lemma jT:V vs sD 10:=Z (H (E MQ)) dv
lemma jU:V CK sD 11:=b8 (H (E Ma)) (H (H Ml)) (I jT a4) (N (O (G Nx)))
lemma jW:V wG tM 9:=Z (E (E MQ)) fG
lemma jX:V AP tM 10:=b8 (G (H Ma)) (F (H Ml)) (I eg (I jW a4)) (N (G Nx))
lemma j3:V CS s3 11:=b8 (F (E Ma)) (E (H Ml)) (I dF a4) (O (O (H Nx)))
lemma j5:V Ao BX 11:=Z (E (G MR)) j3
lemma kd:V By yK 9:=Z (F (H MR)) iW
lemma ke:V zV a3 8:=Z (E (H MR)) f0
lemma kg:V tO a3 7:=b8 (G (E L6)) (G (F Ml)) (I hZ a4) (N (O (H Nx)))
lemma kk:V BL C2 8:=b8 (H (F Ma)) (H (E Ml)) (I (b7 3582 eu) a4) (G (G Nz))
lemma ko:V C8 C4 11:=b8 (E (E Ma)) (F (E Ml)) (I (Z (E (H MS)) kk) (I (Z (G (F MS)) kk) (I (b5 (F (F MS)) (Z (H (F MS)) im)) a4))) (H (G Nz))
lemma kq:V Df Dh 11:=Z (G (E MS)) ko
lemma ks:V Di ss 7:=b8 (G (G Mb)) (E (E Ml)) (I (Z (H (E MS)) dT) a4) (F (G Nz))
lemma kx:V wZ ss 9:=b8 (E (F L9)) (G (G Mm)) (b3 (Z (F (E MS)) ks) (Z (E (E MS)) ft) ec (Z (G (G MT)) dT) a4) (E (G Nz))
lemma ky:V xC ss 9:=Z (H (G MT)) kx
lemma kz:V vN Dr 8:=b8 (E (G L9)) (H (G Mm)) (I (b5 (F (G MT)) dT) a4) (G (H Nz))
lemma kE:V DG DH 11:=Z (F (H MT)) ko
lemma kG:V wi sv 10:=b8 (E (H L9)) (E (G Mm)) (I ip a4) (F (H Nz))
lemma kH:V AP sv 10:=b8 (G (H Ma)) (E (H Mj)) (I gj a4) (E (H Nz))
lemma kI:V Bf sv 11:=b8 (F (H Ma)) (G (H Mm)) (I kG (I kH a4)) (G (F Nz))
lemma kK:V zX a3 8:=Z (H (F MT)) f0
lemma kL:V Ao sv 10:=b8 (F (G Ma)) (H (H Mm)) (I ev (b3 (b7 4094 f0) (b7 4094 ke) (b7 4094 kK) (b7 4094 jd) a4)) (H (F Nz))
lemma kM:V Ao v5 10:=b8 (F (G Ma)) (F (H Mm)) (I hX a4) (F (F Nz))
lemma kP:V tG DP 7:=b8 (E (F L6)) (E (H Mm)) (I (b7 3583 eW) a4) (E (F Nz))
lemma kR:V zY DP 7:=Z (H (E MT)) kP
lemma kW:V Ao a3 10:=j8 (c7 cY (H (G MU)) (t5w [] (by decide) gW) (c7 b9 (F (G MU)) (t5 [cY] kL) (c7 cZ (E (G MU)) (t5 [b9,cY] kM) (c7 cP (G (H MU)) (t5 [cZ,b9,cY] (Z (F (F MT)) kL)) (c7 dg (H (H MU)) (t5 [cP,cZ,b9,cY] (Z (E (F MT)) kM)) (c7 cU (F (H MU)) (t5w [dg,cP,cZ,b9,cY] (by decide) hU) (c7 dh (E (H MU)) (t5 [cU,dg,cP,cZ,b9,cY] (b8 (F (G Ma)) (G (F Mm)) (b3 (b7 3583 f0) (b7 3583 ke) (b7 3583 kK) kP (b3 (Z (G (E MT)) kP) kR (b7 3583 jd) (b7 3583 jc) a4)) (G (E Nz)))) (c7 cV (G (F MU)) (t5 [dh,cU,dg,cP,cZ,b9,cY] (Z (F (E MT)) kL)) (c7 di (H (F MU)) (t5 [cV,dh,cU,dg,cP,cZ,b9,cY] (Z (E (E MT)) kM)) (c0 (a9 (F (G Ma)) (H (F Mm))) (b3 f0 ke kK jd (b3 jc dQ et (Z (G (G MU)) dQ) a4)) (H (E Nz))))))))))))
lemma kY:V AP v5 10:=Z (F (F MU)) ii
lemma la:V Bf tM 11:=b8 (F (H Ma)) (G (E Mm)) (I fo a4) (G (G NA))
lemma lc:V tL DW 7:=Z (E (F MU)) kP
lemma ld:V vA DW 8:=b8 (H (G L9)) (H (E Mm)) (I lc a4) (H (G NA))
lemma lf:V vA DP 8:=Z (G (E MU)) ld
lemma lg:V AX DP 8:=Z (H (E MU)) ld
lemma lh:V zF a3 6:=b8 (G (G Ma)) (F (E Mm)) (I iV a4) (F (G NA))
lemma li:V Bv a3 6:=Z (F (E MU)) lh
lemma lj:V DX a3 6:=Z (E (E MU)) jc
lemma lk:V By a3 8:=b8 (G (F Ma)) (E (E Mm)) (I fg (I lh (I li (b3 lj eW fT dQ a4)))) (E (G NA))
lemma ll:V v4 a3 4:=b8 (H (H L9)) (G (G Mn)) a4 (G (H NA))
lemma lp:V EC DP 8:=b8 (F (G Mb)) (H (G Mn)) (I (b7 3583 lj) (I (b7 3583 (Z (G (G MV)) ll)) (I (b7 3583 (Z (H (G MV)) ll)) a4))) (H (H NA))
lemma lu:V wc a3 7:=b8 (F (H L9)) (E (G Mn)) (I fg a4) (E (H NA))
lemma lw:V vA a3 7:=b8 (H (G L9)) (G (H Mn)) (I (Z (E (G MV)) f2) a4) (G (F NA))
lemma ly:V A7 a3 7:=b8 (H (H Ma)) (H (H Mn)) (I fX (I (Z (G (H MV)) gc) a4)) (H (F NA))
lemma lz:V wi a3 9:=b8 (E (H L9)) (F (H Mn)) (b3 f0 lu lw ly a4) (F (F NA))
lemma lA:V CQ a3 9:=Z (H (H MV)) lz
lemma lC:V wG a3 7:=b8 (H (F L9)) (G (F Mn)) (I ib a4) (G (E NA))
lemma lD:V AG a3 7:=Z (F (H MV)) kg
lemma lE:V Av a3 7:=b8 (E (G Ma)) (H (F Mn)) (I f2 a4) (H (E NA))
lemma lG:V AP a3 9:=b8 (G (H Ma)) (F (F Mn)) (I (b8 (H (E L6)) (E (H Mn)) (I dQ a4) (E (F NA))) (I lC (I kg (b3 lD (Z (E (H MV)) lE) ib ic a4)))) (F (E NA))
lemma lH:V Bf a3 11:=j8 (c7 b9 (F (G MU)) (t5 [] kI) (c7 cP (G (H MU)) (t5 [b9] (Z (G (F MT)) kI)) (c7 cU (F (H MU)) (t5w [cP,b9] (by decide) iB) (c7 cV (G (F MU)) (t5 [cU,cP,b9] (b8 (F (H Ma)) (F (F Mm)) (I (b7 4087 kW) a4) (F (E Nz)))) (c7 cY (H (G MU)) (t5w [cV,cU,cP,b9] (by decide) iz) (c7 cZ (E (G MU)) (t5 [cY,cV,cU,cP,b9] (b8 (F (H Ma)) (E (F Mm)) (I kY a4) (E (E Nz)))) (c7 dg (H (H MU)) (t5 [cZ,cY,cV,cU,cP,b9] la) (c7 dh (E (H MU)) (t5 [dg,cZ,cY,cV,cU,cP,b9] (b8 (F (H Ma)) (F (G Mn)) (I (b7 3583 kW) (b3 lf lg (b7 3583 lk) lp a4)) (F (H NA)))) (c7 di (H (F MU)) (t5 [dh,dg,cZ,cY,cV,cU,cP,b9] (Z (F (G MV)) la)) (c0 (a9 (F (H Ma)) (E (F Mn))) (I kW (I lz (b3 lA lG lk lu a4))) (E (E NA))))))))))))
lemma lI:V Bm a3 11:=Z (G (F MV)) lH
lemma lL:V ER ss 9:=b8 (E (G Mb)) (G (E Mn)) (I hI a4) (G (G NB))
lemma lM:V EU wU 8:=Z (E (F MV)) iw
lemma lN:V xC wU 8:=Z (G (E MV)) fV
lemma lO:V EV sv 8:=b8 (G (H Mb)) (H (E Mn)) (I gi (I io a4)) (H (G NB))
lemma lP:V E7 wU 8:=Z (H (E MV)) lO
lemma lQ:V E9 DP 7:=Z (F (E MV)) kP
lemma lS:V FB a3 5:=Z (E (E MV)) eW
lemma lT:V xR DP 10:=j8 (c7 cY (G (G MW)) (c0 (a9 (H (E L9)) (H (H Mi))) (I (b5 (F (E MD)) fw) a4) (E (G NB))) (c7 cZ (H (G MW)) (c0 (a9 (H (E L9)) (E (E Mn))) (I (Z (H (F MV)) iM) a4) (G (H NB))) (c7 di (F (G MW)) (c0 (a9 (H (E L9)) (E (E Mn))) (I (Z (F (F MV)) iM) a4) (H (H NB))) (c7 dj (E (G MW)) (c0 (a9 (H (E L9)) (E (H Mi))) (I fJ a4) (F (H NB))) (c7 cU (G (H MW)) (c0 (a9 (H (E L9)) (G (G Mo))) (I (b5 (F (G MT)) lL) a4) (E (H NB))) (c7 cV (H (H MW)) (c0 (a9 (H (E L9)) (H (G Mo))) (I (b5 (F (H MW)) lM) (b3 (b5 (F (H MW)) lN) (b7 3575 f1) (b5 (F (H MW)) lP) (b5 (E (H MW)) (b8 (H (H Mb)) (F (E Mn)) (I lQ a4) (F (G NB)))) a4)) (G (F NB))) (c0 (a9 (H (E L9)) (F (G Mo))) (I (b7 3583 f1) (I kR (b3 lQ (b7 3583 gf) (b7 3583 fZ) (b7 3583 lS) a4))) (H (F NB)))))))))
lemma lU:V wL uH 9:=Z (G (F MW)) fG
lemma lW:V FH uJ 8:=Z (H (F MW)) (b8 (F (F L9)) (E (G Mo)) (I (b5 (H (E MA)) fq) a4) (F (F NB)))
lemma lY:V E9 uJ 8:=Z (F (F MW)) (b8 (E (F L6)) (E (H Mh)) (I (b5 (H (E MA)) ex) (I (b5 (H (E MA)) fq) a4)) (E (F NB)))
lemma ma:V FI uJ 8:=Z (E (F MW)) (b8 (G (G Mb)) (G (H Mo)) (I (b5 (H (E MA)) il) a4) (G (E NB)))
lemma mb:V wN uJ 8:=Z (G (E MW)) ey
lemma md:V FK uJ 8:=Z (H (E MW)) ey
lemma mg:V xJ ss 8:=Z (E (E MW)) ee
lemma mh:V FM ss 7:=Z (G (G MX)) fe
lemma ml:V yT ss 7:=Z (G (H MX)) fc
lemma ms:V xR ss 11:=j8 (c7 cP (H (H MD)) (c0 (a9 (H (E L9)) (H (H Mo))) (I (b5 (H (E MC)) lL) a4) (E (E NB))) (c7 cV (H (F MX)) (c0 (a9 (H (E L9)) (H (H Mo))) (I (b5 (F (F MX)) lL) a4) (G (G NC))) (c7 cX (E (F MX)) (c0 (a9 (H (E L9)) (H (H Mo))) (I (b5 (G (E MX)) lL) a4) (H (G NC))) (c7 cY (E (H MD)) (c0 (a9 (H (E L9)) (F (H Mo))) (I (b5 (H (E MA)) lU) (I lW (b3 lY ma mb md a4))) (F (G NC))) (c7 dh (H (E MX)) (c0 (a9 (H (E L9)) (E (H Mo))) (b3 (b5 (F (G MT)) ky) (Z (F (E MW)) (b8 (E (F L6)) (E (H Mh)) (I (b5 (F (G MT)) dT) (I (b5 (F (G MT)) ec) a4)) (H (E NB)))) (b5 (F (G MT)) mg) (b5 (F (G MT)) mh) a4) (E (G NC))) (c7 cZ (F (E MX)) (c0 (a9 (H (E L9)) (G (F Mo))) (b3 (Z (F (G MX)) (b8 (E (F L6)) (E (G Mk)) (I (b5 (H (G MX)) dT) a4) (F (E NB)))) (b5 (E (E MX)) mg) (b5 (G (G MY)) (Z (E (G MX)) fc)) (b5 (E (E MX)) ml) a4) (G (H NC))) (c0 (a9 (H (E L9)) (H (F Mo))) (b3 ky (Z (H (H MX)) fG) (Z (F (H MX)) gZ) (Z (E (H MX)) ee) (b3 mg (Z (G (F MX)) fc) ml mh a4)) (H (H NC)))))))))
lemma mt:V xC uH 9:=Z (H (G MY)) kx
lemma mu:V E9 uH 8:=Z (F (G MY)) fr
lemma mB:V xR uH 11:=j8 (c7 cZ (H (E MJ)) (c0 (a9 (H (E L9)) (E (F Mo))) (I (b5 (G (F ME)) fw) a4) (G (F NC))) (c7 dh (E (H MY)) (c0 (a9 (H (E L9)) (E (F Mo))) (I (b5 (F (E MD)) fw) a4) (H (F NC))) (c7 di (G (F MY)) (c0 (a9 (H (E L9)) (G (E Mo))) (I (b5 (F (F MR)) mt) a4) (F (F NC))) (c7 dj (H (F MY)) (c0 (a9 (H (E L9)) (E (F Mo))) (I (b5 (G (F MF)) fw) a4) (E (F NC))) (c7 cU (H (F MJ)) (c0 (a9 (H (E L9)) (F (H Mo))) (I (b5 (H (E MA)) lU) (I lW (b3 lY ma mb md a4))) (G (E NC))) (c7 cV (E (F MJ)) (c0 (a9 (H (E L9)) (H (E Mo))) (I (b5 (F (F MK)) fw) (b3 (b5 (F (F MK)) mt) (b5 (G (E MJ)) fP) (b5 (F (F MK)) (b8 (H (H Mb)) (F (F Mo)) (I mu a4) (F (H NC)))) (Z (E (G MY)) (b8 (E (F L6)) (E (G Mk)) (I (b5 (H (F MK)) ex) a4) (E (H NC)))) a4)) (H (E NC))) (c0 (a9 (H (E L9)) (F (E Mo))) (b3 fw mt lU gR (b3 mu (Z (G (H MY)) ft) (Z (H (H MY)) ft) (Z (F (H MY)) ks) a4)) (F (E NC)))))))))
lemma mC:V F4 a3 6:=Z (F (F MY)) fC
lemma mD:V wZ a3 7:=b8 (E (F L9)) (E (E Mo)) (I mC a4) (E (E NC))
lemma mE:V AV a3 6:=Z (E (F MY)) gc
lemma mF:V F6 a3 7:=b8 (F (H Mb)) (G (G Mp)) (I ic (I mE a4)) (G (G ND))
lemma mN:V zF sv 7:=b8 (G (G Ma)) (F (H Mp)) (I eZ a4) (G (E ND))
lemma mO:V By sv 9:=j8 (c7 cP (E (H MA)) (c0 (a9 (G (F Ma)) (H (F Mk))) (I (b8 (E (F L6)) (G (H Mp)) (I (b7 4092 eW) a4) (G (F ND))) a4) (H (E ND))) (c7 cU (G (F MA)) (c0 (a9 (G (F Ma)) (H (F Mk))) (I (b8 (E (F L6)) (E (G Mk)) (I (b5 (G (E MC)) dT) a4) (H (F ND))) a4) (F (E ND))) (c7 cW (H (H ME)) (c0 (a9 (G (F Ma)) (F (F Mk))) (I (b8 (E (G L9)) (H (H Mk)) (I (b5 (E (G MZ)) eZ) a4) (F (F ND))) a4) (E (E ND))) (c7 cY (F (F MA)) (c0 (a9 (G (F Ma)) (E (H Mp))) (I (b8 (G (G Ma)) (H (H Mp)) (I (b5 (H (F MK)) fa) a4) (E (F ND))) a4) (G (G NE))) (c0 (a9 (G (F Ma)) (G (F Mp))) (b3 mN eZ (b7 4094 lj) dm (b3 (b7 4094 eW) (b7 4094 fT) (b7 4094 dQ) (b7 4094 fE) a4)) (H (G NE)))))))
lemma mQ:V Gr sv 10:=b8 (H (F Mb)) (F (F Mp)) (I mO a4) (E (G NE))
lemma mR:V Gv sv 10:=Z (G (H MZ)) mQ
lemma mW:V GF sv 5:=Z (E (H MZ)) dr
lemma mX:V GG sv 5:=Z (G (F MZ)) dr
lemma mY:V GH sv 5:=Z (H (F MZ)) dr
lemma mZ:V GI sv 10:=b8 (E (F Mb)) (H (E Mp)) (I mO (I (Z (F (H MZ)) mN) (b3 (b7 4094 mC) mW mX mY a4))) (F (H NE))
lemma no:V BE a3 8:=Z (F (E MZ)) lk
lemma np:V yO a3 6:=Z (E (E MZ)) gx
lemma nq:V zK a3 6:=Z (G (G M0)) gc
lemma nt:V GP a3 8:=b8 (G (E Mb)) (F (G Mq)) (I np (b3 nq lS gB (Z (H (G M0)) iV) a4)) (G (E NE))
lemma nv:V GU DP 8:=Z (F (G M0)) lp
lemma nz:V F6 sv 8:=b8 (F (H Mb)) (G (H Mq)) (I io a4) (F (E NE))
lemma nA:V DG sv 10:=b8 (H (E Mb)) (H (H Mq)) (I (Z (E (G M0)) fG) (I nz (I lO a4))) (E (E NE))
lemma nP:V GP uH 9:=b8 (G (E Mb)) (G (E Mq)) (I (Z (F (F M0)) ij) (I (b8 (E (E Mb)) (E (F Mq)) (I (Z (E (F M0)) eZ) a4) (H (H NF))) (I gu a4))) (F (H NF))
lemma nZ:V Hv a3 7:=b8 (H (G Mc)) (H (H Mr)) (I (Z (H (F M1)) fg) a4) (E (E NF))
lemma n5:V Hy a3 7:=Z (F (F M1)) nZ
lemma oa:V Hz a3 7:=b8 (F (G Mc)) (F (H Mr)) (I gx (I ig a4)) (G (G NH))
lemma oc:V EV a3 7:=b8 (G (H Mb)) (E (H Mr)) (I mE a4) (H (G NH))
lemma oe:V HE a3 7:=b8 (E (G Mc)) (G (F Mr)) (I lh a4) (F (G NH))
lemma og:V HG a3 7:=Z (H (E M1)) oe
lemma oh:V HH a3 9:=b8 (G (H Mc)) (H (F Mr)) (I nt (I n5 (b3 (Z (E (F M1)) oa) (Z (G (E M1)) oc) og li a4))) (E (G NH))
lemma oi:V HL a3 7:=Z (F (E M1)) nZ
lemma oj:V GI a3 9:=b8 (E (F Mb)) (F (F Mr)) (b3 lk oi oe og a4) (G (H NH))
lemma on:V HO a3 8:=b8 (H (H Mc)) (E (F Mr)) (I lC (I oa a4)) (H (H NH))
lemma oo:V HS a3 8:=Z (G (G M2)) on
lemma ou:V Gw a3 11:=j8 (c7 b9 (F (G MU)) (t5 [] (b8 (F (F Mb)) (E (F Mp)) (I (b8 (G (F Mb)) (H (F Mp)) (I mO a4) (F (G NE))) (I mR a4)) (G (H NE)))) (c7 cY (H (G MU)) (t5 [b9] (b8 (F (F Mb)) (G (E Mp)) (I (Z (H (H MZ)) mB) a4) (H (H NE)))) (c7 cP (G (H MU)) (t5 [cY,b9] (b8 (F (F Mb)) (F (E Mp)) (I (Z (F (F MZ)) mZ) a4) (E (H NE)))) (c7 dg (H (H MU)) (t5 [cP,cY,b9] (b8 (F (F Mb)) (G (G Mq)) (I (b8 (E (F Mb)) (E (E Mp)) (I iW a4) (G (F NE))) (I (Z (E (F MZ)) (b8 (H (E L9)) (F (H Mi)) (I fH a4) (H (F NE)))) a4)) (F (F NE)))) (c7 cU (F (H MU)) (t5w [dg,cP,cY,b9] (by decide) (b8 (F (F Mb)) (H (G Mq)) (I (Z (G (E MZ)) ms) a4) (E (F NE)))) (c7 dh (E (H MU)) (t5 [cU,dg,cP,cY,b9] (b8 (F (F Mb)) (E (G Mq)) (I (Z (H (E MZ)) lT) (b3 (b7 3583 lk) (b7 3583 no) (b7 3583 nt) nv a4)) (H (E NE)))) (c7 cW (G (H M2)) (t5 [dh,cU,dg,cP,cY,b9] (b8 (F (F Mb)) (F (H Mq)) (I (Z (G (H M0)) nA) a4) (G (G NF)))) (c7 di (H (F MU)) (t5 [cW,dh,cU,dg,cP,cY,b9] (b8 (F (F Mb)) (E (H Mq)) (I kd (I (Z (H (H M0)) iW) a4)) (H (G NF)))) (c7 cX (H (H M2)) (t5 [di,cW,dh,cU,dg,cP,cY,b9] (b8 (F (F Mb)) (G (H Mr)) (I (Z (F (H M0)) mQ) (I (j8 (c7 b9 (F (G M1)) (c0 (a9 (G (G Mc)) (H (E Mq))) (I (Z (E (H M0)) (b8 (F (F L9)) (G (F Mq)) (I (b7 4092 fT) a4) (F (G NF)))) a4) (E (H NF))) (c7 cP (E (G M1)) (c0 (a9 (G (G Mc)) (F (E Mq))) (I (Z (G (F M0)) (b8 (G (G Mb)) (H (F Mq)) (I (b7 4086 fY) a4) (E (G NF)))) a4) (G (F NF))) (c7 cU (G (H M1)) (c0 (a9 (G (G Mc)) (E (E Mq))) (I (b5 (G (E MX)) kx) a4) (H (F NF))) (c7 cW (H (H M1)) (c0 (a9 (G (G Mc)) (G (G Mr))) (I (Z (H (F M0)) (b8 (F (E Mb)) (F (F Mq)) (I (b7 4086 ll) a4) (G (H NF)))) a4) (F (F NF))) (c7 cY (F (H M1)) (c0 (a9 (G (G Mc)) (H (G Mr))) (I (b5 (E (H M1)) nP) a4) (E (F NF))) (c7 di (G (F M1)) (c0 (a9 (G (G Mc)) (F (G Mr))) (I (Z (G (E M0)) iP) a4) (G (E NF))) (c0 (a9 (G (G Mc)) (E (G Mr))) (I (Z (H (E M0)) eZ) (I (Z (F (E M0)) eZ) (I (b7 4063 mD) (b3 (b7 4063 (Z (E (E M0)) mF)) (b7 4063 np) (b7 4063 (Z (G (G M1)) fC)) (b7 4063 (Z (H (G M1)) fC)) a4)))) (H (E NF)))))))))) a4)) (F (E NF)))) (c0 (a9 (F (F Mb)) (G (E Mr))) (I oh (b3 oj lk no nt (b3 (Z (E (E M1)) f0) oo oi n5 (b3 (Z (H (G M2)) lC) mD (Z (F (G M2)) ly) (Z (E (G M2)) mF) a4)))) (F (H NH))))))))))))
lemma oE:V Ib Ic 8:=Z (E (F M2)) ey
lemma oI:V Ie a3 6:=Z (E (E M2)) gx
lemma oJ:V yD a3 6:=Z (G (G M3)) fC
lemma oL:V yY DW 9:=j8 (c7 cP (F (G M3)) (c0 (a9 (E (E L9)) (H (E Mi))) (I gm a4) (G (E NH))) (c7 cU (E (G M3)) (c0 (a9 (E (E L9)) (H (E Mi))) (I (Z (G (F M2)) (b8 (F (E L6)) (G (G Ms)) (I (b5 (E (F Mz)) dr) a4) (F (F NH)))) a4) (H (E NH))) (c7 cX (G (H M3)) (c0 (a9 (E (E L9)) (F (G Ms))) (I (Z (F (F M2)) (b8 (F (E L9)) (H (G Ms)) (I (b5 (H (F M2)) gv) a4) (E (F NH)))) a4) (F (E NH))) (c7 cZ (H (H M3)) (c0 (a9 (E (E L9)) (E (G Ms))) (I oE a4) (E (E NH))) (c0 (a9 (E (E L9)) (G (H Ms))) (I (Z (G (E M2)) gr) (I (Z (H (E M2)) dT) (I (Z (F (E M2)) dT) (b3 (b7 4079 oI) (b7 4079 oJ) (b7 4079 gw) (b7 4079 (Z (H (G M3)) eW)) a4)))) (G (G NI)))))))
lemma oN:V Ih uH 10:=b8 (F (H Mc)) (H (H Ms)) (I (Z (F (H M3)) oL) (I lU a4)) (H (G NI))
lemma oY:V yY a3 8:=b8 (E (E L9)) (H (E Ms)) (I gx (I np (I gy (b3 oI oJ gz gA a4)))) (H (F NI))
lemma oZ:V zC a3 8:=Z (F (F M3)) oY
lemma pa:V IA a3 7:=Z (E (F M3)) mF
lemma pc:V IC a3 6:=Z (H (E M3)) gc
lemma pd:V ID a3 7:=b8 (H (F Mc)) (F (E Ms)) (I pc a4) (F (F NI))
lemma pe:V IG a3 7:=Z (F (E M3)) pd
lemma ph:V II a3 7:=b8 (F (F Mc)) (E (E Ms)) (I gy (I nq a4)) (E (F NI))
lemma pl:V Il a3 9:=b8 (E (H Mc)) (G (G Mt)) (I oZ (b3 pa (Z (G (E M3)) mF) pd pe (b3 (Z (E (E M3)) oc) (Z (G (G M4)) oc) ph (Z (H (G M4)) ph) a4))) (G (E NI))
lemma pn:V IS a3 8:=b8 (E (F Mc)) (H (G Mt)) (I pe a4) (H (E NI))
lemma px:V Il DW 10:=b8 (E (H Mc)) (E (G Mt)) (I (Z (E (G M4)) oL) (I (Z (G (H M4)) im) (b3 (Z (H (H M4)) im) (b7 4079 pc) (b7 4079 (Z (F (H M4)) gc)) (b7 4079 (Z (E (H M4)) gc)) a4))) (E (E NI))
lemma pJ:V wm a3 9:=Z (G (E M4)) lz
lemma pN:V zO a3 11:=j8 (c7 cP (G (H MU)) (t5 [] (b8 (H (G Ma)) (F (E Mr)) (I (Z (F (H M2)) (b8 (E (H Ma)) (H (E Mr)) (I ip (I gj a4)) (E (H NH)))) a4) (G (F NH)))) (c7 cY (H (G MU)) (t5w [cP] (by decide) (b8 (H (G Ma)) (G (F Ms)) (I mB (I (Z (E (H M2)) (b8 (E (H L9)) (E (E Mr)) (I iq (I fv a4)) (H (F NH)))) (I oN (b3 (b8 (E (H Mc)) (F (H Ms)) (I (Z (E (H M3)) gD) a4) (F (G NI))) (b8 (G (F Mc)) (E (H Ms)) (I (Z (G (F M3)) ip) a4) (E (G NI))) nP ir a4)))) (G (H NI)))) (c7 cU (F (H MU)) (t5w [cY,cP] (by decide) (b8 (H (G Ma)) (H (F Ms)) (I ms a4) (H (H NI)))) (c7 cZ (E (G MU)) (t5 [cU,cY,cP] (b8 (H (G Ma)) (F (F Ms)) (I (Z (H (F M3)) oN) a4) (F (H NI)))) (c7 cV (G (F MU)) (t5 [cZ,cU,cY,cP] (b8 (H (G Ma)) (G (E Ms)) (I (b8 (H (E L9)) (E (F Ms)) (I fP (b3 lM lN (b7 4087 f1) lP a4)) (E (H NI))) a4) (G (F NI)))) (c7 dh (E (H MU)) (t5 [cV,cZ,cU,cY,cP] (b8 (H (G Ma)) (F (G Mt)) (I lT (I (b7 3583 pl) (b3 lg (Z (F (G M4)) ld) (b7 3583 nt) (b7 3583 pn) a4))) (F (E NI)))) (c7 cW (G (H M2)) (t5 [dh,cV,cZ,cU,cY,cP] (b8 (H (G Ma)) (G (H Mt)) (I px a4) (G (G NJ)))) (c7 di (H (F MU)) (t5 [cW,dh,cV,cZ,cU,cY,cP] (b8 (H (G Ma)) (F (F Ms)) (I (b8 (F (H Mc)) (H (H Mt)) (I (Z (G (F M4)) eg) (I (Z (H (F M4)) oL) a4)) (H (G NJ))) a4) (F (G NJ)))) (c7 cX (H (H M2)) (t5 [di,cW,dh,cV,cZ,cU,cY,cP] (b8 (H (G Ma)) (E (H Mt)) (I (Z (F (F M4)) kG) (I (b8 (F (H Mc)) (F (H Mt)) (I (Z (E (F M4)) oL) a4) (E (G NJ))) a4)) (G (H NJ)))) (c7 dj (G (G M5)) (t5 [cX,di,cW,dh,cV,cZ,cU,cY,cP] (b8 (H (G Ma)) (G (F Mt)) (I fp a4) (H (H NJ)))) (c0 (a9 (H (G Ma)) (H (F Mt))) (I pJ (b3 oY oZ nt f1 (b3 pn (Z (H (E M4)) lw) (Z (F (E M4)) nZ) (Z (E (E M4)) lw) a4))) (F (H NJ)))))))))))))
lemma pQ:V AI tM 9:=Z (F (G M5)) fG
lemma pR:V DG tM 10:=b8 (H (E Mb)) (G (E Mt)) (I pQ a4) (H (F NJ))
lemma pU:V vu sv 10:=Z (H (H M5)) nA
lemma pX:V Jl DP 8:=Z (G (F M5)) lp
lemma pZ:V Jn DP 11:=j8 (c7 cY (G (G MW)) (c0 (a9 (H (E Mc)) (H (E Mt))) (I (b8 (G (E Mc)) (F (F Mt)) (I (b7 3519 ll) a4) (E (H NJ))) a4) (F (F NJ))) (c7 cZ (H (G MW)) (c0 (a9 (H (E Mc)) (H (E Mt))) (I (b8 (G (E Mc)) (E (F Mt)) (I (b5 (H (G M5)) fj) a4) (G (F NJ))) a4) (E (F NJ))) (c7 dg (F (F M5)) (c0 (a9 (H (E Mc)) (F (E Mt))) (I (b5 (F (G ML)) (Z (E (G M5)) pR)) a4) (G (E NJ))) (c7 dj (E (G MW)) (c0 (a9 (H (E Mc)) (F (E Mt))) (I (b5 (F (H MM)) (Z (G (H M5)) pR)) a4) (H (E NJ))) (c7 b9 (E (F M5)) (c0 (a9 (H (E Mc)) (F (E Mt))) (I (b5 (G (E M5)) pU) a4) (F (E NJ))) (c7 cV (H (H MW)) (c0 (a9 (H (E Mc)) (E (E Mt))) (I (Z (F (H M5)) kk) a4) (E (E NJ))) (c0 (a9 (H (E Mc)) (G (G Mu))) (I nv (I (Z (E (H M5)) lp) (b3 pX (Z (H (F M5)) lp) (b7 3583 mF) (b7 3583 pa) a4))) (O (G NK)))))))))
lemma qb:V wi uU 11:=b8 (E (H L9)) (H (G Mu)) (I (b5 (H (H MB)) eT) (I iP (I (Z (F (G M6)) ey) (b3 (b7 3838 f0) (b5 (H (H ML)) eZ) (b7 3838 fC) (b5 (H (H MB)) (Z (E (G M6)) gF)) a4)))) (O (O (H NK)))
lemma qc:V Ao Cs 11:=Z (G (H M6)) j3
lemma qd:V Ao Ju 11:=Z (H (H M6)) j3
lemma qj:V JD a3 11:=Z (G (G Na)) lH
lemma qk:V zC v5 9:=Z (H (G Na)) oL
lemma ql:V JF a3 9:=Z (F (G Na)) lz
lemma qm:V AX DW 8:=Z (E (G Na)) ld
lemma qo:V Ao Cr 11:=Z (H (H Na)) j3
lemma qp:V JG ss 12:=b8 (F (E Mc)) (H (H Mu)) (I hU a4) (G (G NM))
lemma qr:V JK sv 7:=Z (E (H Na)) fc
lemma qu:V Cm sv 10:=j8 (c7 cP (E (H MA)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (E (F Mz)) fG) a4) (F (G NM))) (c7 cU (G (F MA)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (H (F Na)) fG) a4) (E (G NM))) (c7 cW (H (H ME)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (E (G MZ)) fG) a4) (G (H NM))) (c7 cY (F (F MA)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (G (H My)) fG) a4) (H (H NM))) (c7 cZ (F (F Na)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (E (F My)) fG) a4) (F (H NM))) (c7 dg (E (F Na)) (c0 (a9 (G (E Ma)) (E (H Mu))) (I (b5 (H (H ML)) fG) a4) (E (H NM))) (c0 (a9 (G (E Ma)) (G (F Mu))) (I fG (I qr (I (b8 (E (E Mc)) (F (H Mu)) (I eH a4) (H (G NM))) (b3 (Z (G (F Na)) eH) mW mX mY a4)))) (G (F NM)))))))))
lemma qA:V Gd uH 12:=j8 (c7 cP (G (F MJ)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (G (H MH)) mB) a4) (H (F NM))) (c7 cU (H (F MJ)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (F (F MJ)) ms) a4) (F (F NM))) (c7 cV (E (F MJ)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (F (F MK)) mB) a4) (E (F NM))) (c7 cX (H (G Nb)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (E (H M1)) mB) a4) (G (E NM))) (c7 cZ (H (E MJ)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (G (F ME)) mB) a4) (H (E NM))) (c7 dh (E (H MY)) (c0 (a9 (E (H Mb)) (H (F Mu))) (I (b5 (F (E MD)) mB) a4) (F (E NM))) (c0 (a9 (E (H Mb)) (F (F Mu))) (b3 mB (Z (G (E Na)) qu) gO (Z (H (E Na)) fv) (b3 (Z (F (E Na)) fv) (Z (E (E Na)) kx) gS (Z (G (G Nb)) ft) a4)) (E (E NM)))))))))
lemma qB:V JU v5 10:=Z (F (G Nb)) qu
lemma qC:V JJ a3 10:=Z (E (G Nb)) kW
lemma qF:V JR a3 8:=Z (F (H Nb)) f0
lemma qG:V JY JX 13:=j8 (c7 b9 (E (H Nb)) (c0 (a9 (G (G Md)) (E (F Mu))) (I (b5 (G (F Nb)) (Z (G (H Na)) j3)) a4) (O (G NN))) (c7 cP (H (F Nb)) (c0 (a9 (G (G Md)) (E (F Mu))) (I (b5 (F (F Nb)) qo) a4) (N (G NN))) (c7 cU (E (F Nb)) (c0 (a9 (G (G Md)) (G (E Mu))) (I (b5 (G (E Nb)) qp) a4) (O (H NN))) (c7 cX (H (E Nb)) (c0 (a9 (G (G Md)) (H (E Mu))) (I (b5 (F (E Nb)) (Z (F (H Na)) j3)) a4) (N (H NN))) (c7 cY (E (E Nb)) (c0 (a9 (G (G Md)) (F (E Mu))) (I (b5 (G (G Nc)) qA) a4) (O (F NN))) (c7 dg (H (G Nc)) (c0 (a9 (G (G Md)) (E (F Mu))) (I (b5 (F (G Nc)) qd) a4) (N (F NN))) (c7 dh (E (G Nc)) (c0 (a9 (G (G Md)) (E (E Mu))) (I (b5 (G (H Nc)) kq) a4) (O (E NN))) (c7 di (H (H Nc)) (c0 (a9 (G (G Md)) (E (F Mu))) (I (b5 (F (H Nc)) j5) a4) (N (E NN))) (c0 (a9 (G (G Md)) (G (G Mv))) (I (b5 (E (H Nc)) qB) (I (b7 3959 qC) (I (b5 (E (H Nc)) hX) (b3 (b5 (E (H Nc)) (Z (G (H Nb)) ev)) (Z (H (H Nb)) ey) (b7 3959 ke) (b7 3959 qF) a4)))) NO)))))))))
lemma qK:V Kd uH 10:=b8 (H (G Md)) (H (G Mv)) (I gQ a4) (O (O (G NP)))
lemma qM:V CS a3 10:=Z (G (E Nc)) kW
lemma qO:V Cm tM 10:=b8 (G (E Ma)) (E (H Mu)) (I jW a4) (N (O (G NP)))
lemma qS:V JD uH 12:=Z (G (G Nd)) iz
lemma qV:V tw uO 10:=Z (E (G Nd)) kH
lemma q3:V Hv sv 8:=b8 (H (G Mc)) (E (G Mv)) (I mN a4) (N (O (H NP)))
lemma rf:V tO DW 8:=b8 (G (E L6)) (F (F Mv)) (I lc a4) (N (O (G NR)))
lemma ri:V JG sv 11:=b8 (F (E Mc)) (E (F Mv)) (I (b7 4094 kW) a4) (N (G NR))
lemma rj:V JG wU 11:=Z (F (H Nf)) ri
lemma rl:V Kz sv 11:=b8 (G (H Md)) (G (E Mv)) (I (Z (E (H Nf)) nA) a4) (G (H NR))
lemma ru:V AP yB 10:=Z (F (F Ng)) kH
lemma rR:V Ln sv 10:=Z (H (E Nh)) qO
lemma rT:V Jn sv 11:=b8 (H (E Mc)) (F (E Mt)) (I pU a4) (N (G NU))
lemma rX:V Gd a3 10:=b8 (E (H Mb)) (E (E Mw)) (b3 ke qF iZ f1 a4) (N (H NU))
lemma sc:V Cm a3 8:=b8 (G (E Ma)) (O (O (G Mx))) (I lC a4) (O (O (F NU)))
lemma sg:V Ls a3 10:=b8 (O (O Me)) (N (O (G Mx))) (I oY (b3 on oo (Z (G (G Ni)) on) (Z (H (G Ni)) on) (b3 sc (Z (F (G Ni)) sc) (Z (E (G Ni)) sc) (Z (G (H Ni)) sc) a4))) (N (O (F NU)))
lemma so:V K9 a3 9:=b8 (E (F Md)) (N (H Mx)) (I lk (b3 lu lC (Z (E (H Ni)) lu) lE a4)) (N (E NU))
abbrev Oq:=l6 c9 g4 LR DP
abbrev Os:List g7:=[⟨0,Nat.sub LS (f7 Oq),Oq⟩]
abbrev Ou:=Os.flatMap (fun s=>u9 c9 LQ Bk 13 (true,s))
abbrev Ov:=Fu c9 g4 LP LQ Bk 13
set_option maxHeartbeats 0 in
lemma Ow:(Ou.take 1).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ox:((Ou.drop 1).take 3).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oy:((Ou.drop 4).take 5).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oz:((Ou.drop 9).take 1).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OA:((Ou.drop 10).take 3).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OB:((Ou.drop 13).take 4).all Ov=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OC:(Ou.drop 17).all Ov=true:=by decide +kernel
lemma OD:Ou.all Ov=true:=Xz Ow (y6 Ox (y6 Oy (y6 Oz (y6 OA (y6 OB OC)))))
set_option maxHeartbeats 0 in
lemma Ot:Os.all (w7 c9 g4 LP LQ Bk 14)=true:=Eg c9 g4 LP LQ Bk 11 Os (by decide +kernel) OD
lemma Op:U c9 DP 14 DP:=x4 (a9 (N Me) (O (O (F Mx)))) (I (b7 3583 lH) (I (b7 3583 lI) (b3 (Z (F (G MZ)) (j8 (c7 cP (H (E MY)) (c0 (a9 (E (H Mb)) (H (G Mp))) (I (b5 (F (E MY)) lT) a4) (H (G ND))) (c7 cU (G (H MW)) (c0 (a9 (E (H Mb)) (F (G Mp))) (I (b5 (F (G MT)) ms) a4) (F (G ND))) (c7 cV (H (H MW)) (c0 (a9 (E (H Mb)) (H (G Mp))) (I (b5 (E (H MW)) lT) a4) (E (G ND))) (c7 cX (E (E MY)) (c0 (a9 (E (H Mb)) (H (G Mp))) (I (b5 (G (G MZ)) lT) a4) (G (H ND))) (c7 cY (G (G MW)) (c0 (a9 (E (H Mb)) (F (G Mp))) (I (b5 (F (E MD)) mB) a4) (H (H ND))) (c7 cZ (H (G MW)) (c0 (a9 (E (H Mb)) (H (G Mp))) (I (b5 (H (G MZ)) lT) a4) (F (H ND))) (c0 (a9 (E (H Mb)) (E (G Mp))) (I lT (b3 (b7 3583 ke) (b7 3583 iZ) (b7 3583 mD) (b7 3583 (Z (G (E MY)) mF)) a4)) (E (H ND))))))))))) (b7 3583 ou) (b7 3583 pN) pZ (b3 (Z (H (E M5)) pZ) lf lp pX a4)))) Ot
abbrev ON:=l6 c9 g4 LT Ic
abbrev OO:List g7:=[⟨0,Nat.sub LU (f7 ON),ON⟩]
abbrev OQ:=OO.flatMap (fun s=>u9 c9 LQ BC 13 (true,s))
abbrev OR:=Fu c9 g4 LP LQ BC 13
set_option maxHeartbeats 0 in
lemma OT:(OQ.take 5).all OR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OU:(OQ.drop 5).all OR=true:=by decide +kernel
lemma OV:OQ.all OR=true:=Xz OT OU
set_option maxHeartbeats 0 in
lemma OP:OO.all (w7 c9 g4 LP LQ BC 14)=true:=Eg c9 g4 LP LQ BC 11 OO (by decide +kernel) OV
lemma OM:U c9 Ic 14 Ic:=x4 (a9 (N Me) (N (O (F Mx)))) (b3 (b7 3951 qj) (b7 3951 lI) (b5 (F (H Nk)) kY) (b5 (F (H Nk)) qk) (b3 oE (b7 3951 ql) (b7 3951 pJ) (b5 (E (H Nk)) qm) a4)) OP
abbrev Pb:=l6 c9 g4 LV v5
abbrev Pc:List g7:=[⟨0,Nat.sub LW (f7 Pb),Pb⟩]
abbrev Pe:=Pc.flatMap (fun s=>u9 c9 LQ zT 13 (true,s))
abbrev Pf:=Fu c9 g4 LP LQ zT 13
set_option maxHeartbeats 0 in
lemma Pg:(Pe.take 4).all Pf=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ph:((Pe.drop 4).take 5).all Pf=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pi:(Pe.drop 9).all Pf=true:=by decide +kernel
lemma Pj:Pe.all Pf=true:=Xz Pg (y6 Ph Pi)
set_option maxHeartbeats 0 in
lemma Pd:Pc.all (w7 c9 g4 LP LQ zT 14)=true:=Eg c9 g4 LP LQ zT 11 Pc (by decide +kernel) Pj
lemma Pa:U c9 v5 14 v5:=x4 (a9 (N Me) (N (F Mx))) (I (Z (E (F Nc)) qK) (I (b7 3967 qC) (I (b7 3967 qM) (b3 qB (Z (H (E Nc)) qu) (Z (F (E Nc)) qO) (b8 (E (H Mc)) (F (H Ms)) (I qk a4) (N (G NP))) a4)))) Pd
abbrev Pm:=l6 c9 g4 LY LX
abbrev Pn:List g7:=[⟨0,Nat.sub 17969 (f7 Pm),Pm⟩]
set_option maxHeartbeats 0 in
lemma Po:Pn.all (w7 c9 g4 LP LQ 16912 14)=true:=by decide +kernel
lemma Pl:U c9 LX 14 LX:=x4 (a9 (N Me) (G (E Mx))) (I (b5 (H (E Nk)) iz) (I (b5 (H (E Nk)) qS) (I (b5 (H (E Nk)) iA) a4))) Po
abbrev Pw:=l6 c9 g4 LZ DW
abbrev Px:List g7:=[⟨0,Nat.sub L0 (f7 Pw),Pw⟩]
abbrev Pz:=Px.flatMap (fun s=>u9 c9 LQ Ku 13 (true,s))
abbrev PA:=Fu c9 g4 LP LQ Ku 13
set_option maxHeartbeats 0 in
lemma PB:(Pz.take 3).all PA=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PC:((Pz.drop 3).take 3).all PA=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PD:((Pz.drop 6).take 3).all PA=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PE:((Pz.drop 9).take 5).all PA=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PF:(Pz.drop 14).all PA=true:=by decide +kernel
lemma PG:Pz.all PA=true:=Xz PB (y6 PC (y6 PD (y6 PE PF)))
set_option maxHeartbeats 0 in
lemma Py:Px.all (w7 c9 g4 LP LQ Ku 14)=true:=Eg c9 g4 LP LQ Ku 11 Px (by decide +kernel) PG
lemma Pv:U c9 DW 14 DW:=x4 (a9 (N Me) (H (E Mx))) (I (Z (E (G Nf)) fG) (I (b7 4079 lH) (I (b7 4079 qj) (b3 (b7 4079 lI) (b7 4079 ou) (b8 (E (G Md)) (H (F Mv)) (I oL a4) (O (O (G NR)))) px (b3 rf (Z (G (H Nf)) rf) qm (Z (H (H Nf)) ld) a4))))) Py
abbrev PL:=l6 c9 g4 L1 sv
abbrev PM:List g7:=[⟨0,Nat.sub L2 (f7 PL),PL⟩]
abbrev PO:=PM.flatMap (fun s=>u9 c9 LQ At 13 (true,s))
abbrev PP:=Fu c9 g4 LP LQ At 13
set_option maxHeartbeats 0 in
lemma PQ:(PO.take 1).all PP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PS:((PO.drop 1).take 1).all PP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PT:((PO.drop 2).take 15).all PP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma PU:(PO.drop 17).all PP=true:=by decide +kernel
lemma PV:PO.all PP=true:=Xz PQ (y6 PS (y6 PT PU))
set_option maxHeartbeats 0 in
lemma PN:PM.all (w7 c9 g4 LP LQ At 14)=true:=Eg c9 g4 LP LQ At 11 PM (by decide +kernel) PV
lemma PK:U c9 sv 14 sv:=x4 (a9 (N Me) (F (E Mx))) (I ri (b3 (b8 (E (H Md)) (G (H Mw)) (I (b8 (F (H Md)) (E (G Mw)) (I ev a4) (G (F NT))) (I (Z (F (F Nh)) qK) a4)) (H (F NT))) (Z (E (F Nh)) rl) (b8 (H (F Md)) (F (H Mw)) (I kH (I (b8 (G (F Md)) (H (H Mw)) (I (Z (G (E Nh)) gj) a4) (F (F NT))) a4)) (E (F NT))) (b8 (F (F Md)) (E (H Mw)) (I mZ a4) (G (E NT))) (b3 (b8 (G (E Md)) (H (F Mw)) (I (b8 (E (F Md)) (G (F Mw)) (I fG (I mO a4)) (H (E NT))) a4) (F (E NT))) (b8 (H (E Md)) (F (F Mw)) (I nA a4) (E (E NT))) (b8 (F (E Md)) (E (F Mw)) (I (b7 4094 qM) a4) (O (O (G NU)))) (b8 (E (E Md)) (G (E Mw)) (I rR (I mR a4)) (N (O (G NU)))) (b3 rT (b8 (O (O Me)) (F (E Mw)) (I (b8 (H (H Mc)) (H (E Mw)) (I fG a4) (O (O (H NU)))) (I rR a4)) (N (O (H NU)))) (Z (F (E Nh)) rT) (b7 4094 qj) a4)))) PN
abbrev PX:=l6 c9 g4 L3 a3
abbrev PY:List g7:=[⟨0,Nat.sub L5 (f7 PX),PX⟩]
abbrev Qa:=PY.flatMap (fun s=>u9 c9 LQ L4 13 (true,s))
abbrev Qb:=Fu c9 g4 LP LQ L4 13
set_option maxHeartbeats 0 in
lemma Qc:(Qa.take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qd:((Qa.drop 1).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qe:((Qa.drop 2).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qf:((Qa.drop 3).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qg:((Qa.drop 4).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qh:((Qa.drop 5).take 4).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qi:((Qa.drop 9).take 2).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qj:((Qa.drop 11).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qk:((Qa.drop 12).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ql:((Qa.drop 13).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qm:((Qa.drop 14).take 3).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qn:((Qa.drop 17).take 3).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qo:((Qa.drop 20).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qp:((Qa.drop 21).take 2).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qq:((Qa.drop 23).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qr:((Qa.drop 24).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qs:((Qa.drop 25).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qt:((Qa.drop 26).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qu:((Qa.drop 27).take 2).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qv:((Qa.drop 29).take 2).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qw:((Qa.drop 31).take 9).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qx:((Qa.drop 40).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qy:((Qa.drop 41).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qz:((Qa.drop 42).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QA:((Qa.drop 43).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QB:((Qa.drop 44).take 3).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QC:((Qa.drop 47).take 2).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QD:((Qa.drop 49).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QE:((Qa.drop 50).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QF:((Qa.drop 51).take 1).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QG:((Qa.drop 52).take 5).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QH:((Qa.drop 57).take 11).all Qb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QI:(Qa.drop 68).all Qb=true:=by decide +kernel
lemma QJ:Qa.all Qb=true:=Xz Qc (y6 Qd (y6 Qe (y6 Qf (y6 Qg (y6 Qh (y6 Qi (y6 Qj (y6 Qk (y6 Ql (y6 Qm (y6 Qn (y6 Qo (y6 Qp (y6 Qq (y6 Qr (y6 Qs (y6 Qt (y6 Qu (y6 Qv (y6 Qw (y6 Qx (y6 Qy (y6 Qz (y6 QA (y6 QB (y6 QC (y6 QD (y6 QE (y6 QF (y6 QG (y6 QH QI)))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma PZ:PY.all (w7 c9 g4 LP LQ L4 14)=true:=Eg c9 g4 LP LQ L4 11 PY (by decide +kernel) QJ
lemma PW:U c9 a3 14 a3:=x4 (a9 (N Me) (E (E Mx))) (I ou (I pN (b3 kW qC qM rX (b3 (Z (E (E Nh)) rX) sg (Z (H (H Ni)) sg) lz (b3 lA ql pJ (Z (F (H Ni)) (b8 (H (F Mb)) (N (G Mx)) (I lk (I kK a4)) (N (F NU)))) (b3 (b8 (F (H Mc)) (O (O (H Mx))) (I oY (I oZ a4)) (O (O (E NU)))) (b8 (N (O Me)) (N (O (H Mx))) (I oY (I nt a4)) (N (O (E NU)))) pl (Z (G (F Ni)) so) (b3 (Z (H (F Ni)) so) oh oj lG a4))))))) PZ
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 LP LQ 0 0 14 []=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:(u7 LQ 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I (i1 h9 i2 (F (F Ni)) eN) (I (i1 h9 i2 (E (F Ni)) (b8 (G (G L9)) (G (F Mg)) (I (Z (G (F MC)) dV) a4) (G (G No)))) (I (i1 h9 i2 (G (E Ni)) dF) (I (i1 h9 i2 (H (E Ni)) (Z (H (F MC)) dF)) (I (i1 h9 i2 (F (E Ni)) (b8 (H (G Ma)) (E (G Mj)) (I (b5 (G (E MH)) fp) (I (b5 (G (E MH)) (j8 (c7 cY (E (H MF)) (c0 (a9 (H (E L9)) (H (H Mi))) (I (b5 (G (F MF)) fw) a4) (H (H Nq))) (c7 cZ (H (F MF)) (c0 (a9 (H (E L9)) (F (H Mi))) (I (b5 (F (F MF)) fH) a4) (F (H Nq))) (c7 dh (E (F MF)) (c0 (a9 (H (E L9)) (E (H Mi))) (I fJ a4) (E (H Nq))) (c7 di (G (E MF)) (c0 (a9 (H (E L9)) (G (F Mi))) (I (Z (H (F ME)) (b8 (E (G L6)) (E (G Mf)) (I (b5 (G (F ME)) eC) a4) (H (E Np)))) a4) (G (F Nq))) (c7 cU (H (E MF)) (c0 (a9 (H (E L9)) (H (H Mi))) (I (b5 (F (E MF)) (Z (F (F ME)) (b8 (G (F L9)) (F (E Mh)) (I eR a4) (F (E Np))))) a4) (H (F Nq))) (c7 cV (E (E MF)) (c0 (a9 (H (E L9)) (F (H Mi))) (I (b5 (G (G MG)) fP) a4) (F (F Nq))) (c0 (a9 (H (E L9)) (H (F Mi))) (I (Z (H (E ME)) fR) (I (Z (E (E ME)) fV) (b3 (b7 2047 f1) (b7 2047 (Z (G (H MF)) f2)) (b7 2047 (Z (H (H MF)) fC)) (b7 2047 gf) a4))) (E (F Nq))))))))))) (I (b5 (H (E MH)) (Z (E (G MG)) gj)) (b3 (b5 (G (E MH)) (Z (F (H MH)) gD)) (Z (G (F MH)) (b8 (G (G Ma)) (H (G Mj)) (I (b5 (H (G My)) (Z (E (H MH)) gF)) a4) (N (O (F Nr))))) (Z (F (F MH)) gK) (Z (E (F MH)) gK) a4)))) (O (O (E Nr))))) (I (i1 h9 i2 (E (E Ni)) dw) (I (i1 h9 i2 (G (G Nj)) (j8 (c7 cY (E (H MF)) (t5 [] (b5 (G (F MF)) iA)) (c7 cU (H (E MF)) (t5 [cY] (b5 (F (E MF)) (Z (H (E MK)) iB))) (c7 cZ (H (F MF)) (c0 (a9 (E (F Ma)) (F (E Mk))) (I (b5 (E (G MM)) iD) a4) (N (H Nu))) (c7 dg (G (H MM)) (c0 (a9 (E (F Ma)) (E (E Mk))) (I (b5 (H (H MM)) (Z (E (E MK)) (b8 (E (H Ma)) (F (G Mk)) (I eT a4) (H (H Nt))))) a4) (O (O (F Nu)))) (c7 dh (E (F MF)) (c0 (a9 (E (F Ma)) (F (E Mk))) (I (b5 (F (H MM)) iD) a4) (N (O (F Nu)))) (c7 b9 (E (H MM)) (c0 (a9 (E (F Ma)) (G (G Ml))) (I dw a4) (N (F Nu))) (c7 cV (E (E MF)) (c0 (a9 (E (F Ma)) (G (G Ml))) (I dG a4) (O (O (E Nu)))) (c7 cW (G (F MM)) (c0 (a9 (E (F Ma)) (G (G Ml))) (I dW a4) (N (O (E Nu)))) (c7 cX (H (F MM)) (c0 (a9 (E (F Ma)) (G (G Ml))) (I eN a4) (N (E Nu))) (c0 (a9 (E (F Ma)) (H (G Ml))) (I (Z (G (G ML)) fl) (b3 (Z (H (G ML)) fG) (Z (H (E ML)) iW) ew (Z (F (E ML)) ee) (b3 (b7 2047 iZ) (Z (G (G MM)) fe) (Z (H (G MM)) dT) (b7 2047 (Z (F (G MM)) jd)) a4))) Nv)))))))))))) (I (i1 h9 i2 (H (G Nj)) jv) (I (i1 h9 i2 (F (G Nj)) (Z (F (F MO)) (b8 (G (E Ma)) (E (G Ml)) (I (Z (H (F MO)) dV) a4) (N (O Nw))))) (I (i1 h9 i2 (E (G Nj)) (Z (E (F MO)) dF)) (I (i1 h9 i2 (G (H Nj)) (Z (G (E MO)) dF)) (I (i1 h9 i2 (H (H Nj)) jS) (I (i1 h9 i2 (F (H Nj)) (Z (F (E MQ)) jU)) (I (i1 h9 i2 (E (H Nj)) (j8 (c7 cY (H (F MR)) (t5 [] (b5 (F (F MR)) iz)) (c7 cU (E (F MR)) (t5 [cY] (b5 (G (E MR)) iB)) (c7 cZ (H (E MR)) (c0 (a9 (F (H Ma)) (H (F Ml))) (I (b5 (F (E MR)) (Z (G (G MR)) jX)) a4) (N (H Nx))) (c7 dg (E (E MR)) (c0 (a9 (F (H Ma)) (H (F Ml))) (I (b5 (G (G MS)) jX) a4) (O (O (F Nx)))) (c7 dh (H (G MS)) (c0 (a9 (F (H Ma)) (F (F Ml))) (I (b5 (F (G MS)) (Z (H (G MR)) fo)) a4) (N (O (F Nx)))) (c7 b9 (E (G MS)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I (Z (F (G MR)) j3) a4) (N (F Nx))) (c7 cP (G (H MS)) (c0 (a9 (F (H Ma)) (E (F Ml))) (I jS a4) (O (O (E Nx)))) (c7 cV (H (H MS)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I j5 a4) (N (O (E Nx)))) (c7 cW (F (H MS)) (c0 (a9 (F (H Ma)) (E (F Ml))) (I jE a4) (N (E Nx))) (c0 (a9 (F (H Ma)) (G (E Ml))) (I (Z (G (H MR)) fl) (I (Z (H (H MR)) fG) (b3 kd jI jL (b7 3071 ke) (b3 iR (Z (G (F MR)) dT) (b7 3071 kg) (b7 3071 jd) a4)))) Ny)))))))))))) (I (i1 h9 i2 (G (F Nj)) ko) (I (i1 h9 i2 (H (F Nj)) (Z (E (F MS)) ko)) (I (i1 h9 i2 (F (F Nj)) kq) (I (i1 h9 i2 (E (F Nj)) (b8 (H (G Mb)) (F (G Mm)) (b3 (b5 (F (G MT)) ky) (Z (E (G MT)) kz) (Z (G (H MT)) kz) (Z (H (H MT)) kz) a4) (H (H Nz)))) (I (i1 h9 i2 (G (E Nj)) kE) (I (i1 h9 i2 (H (E Nj)) (Z (E (H MT)) ko)) (I Op (I (i1 h9 i2 (F (E Nj)) jl) (I (i1 h9 i2 (E (E Nj)) (Z (F (E M5)) (b8 (G (G L9)) (G (F Mg)) (I jT a4) (N (G NK))))) (I (i1 h9 i2 (G (G Nk)) (Z (E (E M5)) dv)) (I (i1 h9 i2 (H (G Nk)) (Z (G (G M6)) dv)) (I (i1 h9 i2 (F (G Nk)) (Z (H (G M6)) dv)) (I (i1 h9 i2 (E (G Nk)) qb) (I (i1 h9 i2 (G (H Nk)) (j8 (c7 cY (H (F ML)) (t5 [] (b5 (E (F MK)) iz)) (c7 cU (F (F M6)) (t5 [cY] (b5 (H (G MX)) iB)) (c7 cZ (E (F M6)) (c0 (a9 (F (H Ma)) (F (G Mu))) (I (b5 (G (E M6)) fo) a4) (N (O (H NK)))) (c7 dh (F (F ML)) (c0 (a9 (F (H Ma)) (F (G Mu))) (I (b5 (F (G ML)) fo) a4) (N (H NK))) (c7 di (E (F ML)) (c0 (a9 (F (H Ma)) (H (F Ml))) (I (b5 (G (G MS)) jX) a4) (O (F NK))) (c7 b9 (G (E ML)) (c0 (a9 (F (H Ma)) (E (G Mu))) (I qb a4) (N (F NK))) (c7 cP (H (E M6)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I qc a4) (O (O (E NK)))) (c7 cV (F (E M6)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I qd a4) (N (O (E NK)))) (c7 cW (E (E M6)) (c0 (a9 (F (H Ma)) (E (F Ml))) (I (Z (F (H M6)) dW) a4) (N (E NK))) (c0 (a9 (F (H Ma)) (G (H Mu))) (b3 fm pQ iW (Z (E (H M6)) ev) (b3 ef (b7 3839 f0) iS (Z (G (F M6)) fe) (b3 (Z (H (F M6)) dT) (b7 3839 lD) (b7 3839 nZ) (b7 3839 jd) a4))) NL)))))))))))) (I (i1 h9 i2 (H (H Nk)) dX) (I OM (I (i1 h9 i2 (G (F Nk)) qG) (I (i1 h9 i2 (H (F Nk)) (Z (G (F Nc)) jU)) (I (i1 h9 i2 (F (F Nk)) (Z (H (F Nc)) dF)) (I (i1 h9 i2 (E (F Nk)) (Z (F (F Nc)) jU)) (I Pa (I (i1 h9 i2 (G (E Nk)) (b5 (E (H M1)) (Z (E (E Nc)) gW))) (I Pl (I (i1 h9 i2 (F (E Nk)) (b5 (F (F MK)) gW)) (I (i1 h9 i2 (E (E Nk)) (b5 (H (E MA)) gW)) (I (i1 h9 i2 (G Nl) (b5 (G (H MH)) gW)) (I (i1 h9 i2 (O (H Nl)) (b5 (H (F MK)) gW)) (I (i1 h9 i2 (N (H Nl)) gW) (I (i1 h9 i2 (O (F Nl)) (j8 (c7 cU (G (H M1)) (t5 [] (b5 (G (E MX)) (Z (H (G Nd)) iB))) (c7 cY (F (H M1)) (t5 [cU] (b5 (E (H M1)) qS)) (c7 b9 (F (G M1)) (c0 (a9 (F (G Md)) (G (H Mv))) (I (b5 (G (E Nd)) (Z (F (G Nd)) kG)) a4) (N (H NP))) (c7 cV (H (E Nd)) (c0 (a9 (F (G Md)) (H (H Mv))) (I (b5 (F (E Nd)) qV) a4) (O (O (F NP)))) (c7 cW (H (H M1)) (c0 (a9 (F (G Md)) (H (H Mv))) (I (b5 (E (E Nd)) qV) a4) (N (O (F NP)))) (c7 cZ (G (G Nf)) (c0 (a9 (F (G Md)) (F (H Mv))) (I dY a4) (N (F NP))) (c7 dg (H (G Nf)) (c0 (a9 (F (G Md)) (F (H Mv))) (I jl a4) (O (O (E NP)))) (c7 dh (F (G Nf)) (c0 (a9 (F (G Md)) (E (H Mv))) (I ko a4) (N (O (E NP)))) (c7 di (G (F M1)) (c0 (a9 (F (G Md)) (F (H Mv))) (I jv a4) (N (E NP))) (c0 (a9 (F (G Md)) (G (F Mv))) (I jm (I (Z (G (H Nd)) fG) (I (Z (H (H Nd)) fG) (b3 (Z (F (H Nd)) mO) jn (Z (E (H Nd)) (b8 (E (G Ma)) (F (G Mv)) (I fr a4) (O (O (H NP))))) (Z (G (F Nd)) it) (b3 (Z (H (F Nd)) nz) (Z (F (F Nd)) q3) (b7 4063 (Z (E (F Nd)) f0)) (b7 4063 qF) a4))))) NQ)))))))))))) (I Pv (I (i1 h9 i2 (N (F Nl)) (j8 (c7 cZ (H (E Nf)) (t5 [] qG) (c7 b9 (F (E Nf)) (c0 (a9 (G (G Md)) (F (E Mv))) (I (b5 (E (E Nf)) rj) a4) (F (H NR))) (c7 cP (G (G Ng)) (c0 (a9 (G (G Md)) (F (E Mv))) (I (b5 (H (G Ng)) rj) a4) (E (H NR))) (c7 cU (F (G Ng)) (c0 (a9 (G (G Md)) (G (E Mu))) (I (b5 (F (F MX)) qp) a4) (O (O (F NR)))) (c7 cX (E (G Ng)) (c0 (a9 (G (G Md)) (F (E Mv))) (I (b5 (G (H Ng)) rj) a4) (N (O (F NR)))) (c7 cY (H (H Ng)) (c0 (a9 (G (G Md)) (F (E Mu))) (I (b5 (F (F MK)) qA) a4) (N (F NR))) (c7 dg (F (H Ng)) (c0 (a9 (G (G Md)) (E (F Mu))) (I qd a4) (G (E NR))) (c7 dh (E (H Ng)) (c0 (a9 (G (G Md)) (E (E Mu))) (I kq a4) (H (E NR))) (c7 di (G (F Ng)) (c0 (a9 (G (G Md)) (E (F Mu))) (I j5 a4) (F (E NR))) (c7 dj (H (F Ng)) (c0 (a9 (G (G Md)) (E (E Mv))) (I j3 a4) (E (E NR))) (c0 (a9 (G (G Md)) (G (G Mw))) (I (Z (G (F Nf)) rl) (I (Z (H (F Nf)) qu) (b3 (b7 4087 qC) fP hW (Z (F (F Nf)) ev) (b3 (Z (E (F Nf)) (b8 (H (H Md)) (H (E Mv)) (I qr a4) (H (H NR)))) lM lN (b7 4087 ke) (b3 (b7 4087 kK) (b7 4087 qF) (b7 4087 f1) (b7 4087 (Z (G (E Nf)) f0)) a4))))) NS))))))))))))) (I (i1 h9 i2 (O (E Nl)) hU) (I (i1 h9 i2 (N (E Nl)) (j8 (c7 cU (G (G MH)) (t5 [] (b5 (H (E MC)) iB)) (c7 cY (E (G MH)) (t5 [cU] (b5 (G (H MH)) iz)) (c7 b9 (E (G Nh)) (c0 (a9 (F (H Ma)) (F (G Mu))) (I (b5 (E (F Mz)) kG) a4) (G (G NT))) (c7 cV (G (H Nh)) (c0 (a9 (F (H Ma)) (H (F Ml))) (I (b5 (H (H Nh)) ru) a4) (H (G NT))) (c7 cW (H (G MH)) (c0 (a9 (F (H Ma)) (H (F Ml))) (I (b5 (H (F M2)) ru) a4) (F (G NT))) (c7 cZ (F (H Nh)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I qo a4) (E (G NT))) (c7 dg (E (H Nh)) (c0 (a9 (F (H Ma)) (G (G Mk))) (I qc a4) (G (H NT))) (c7 dh (G (F Nh)) (c0 (a9 (F (H Ma)) (H (G Mw))) (I kE a4) (H (H NT))) (c7 di (H (F Nh)) (c0 (a9 (F (H Ma)) (E (F Ml))) (I jS a4) (F (H NT))) (c0 (a9 (F (H Ma)) (F (G Mw))) (I (Z (E (F Ng)) fG) (I (Z (G (E Ng)) fG) (b3 (Z (H (E Ng)) mO) (Z (F (E Ng)) ev) (Z (E (E Ng)) fr) (Z (G (G Nh)) it) (b3 (Z (H (G Nh)) nz) (Z (F (G Nh)) q3) (b7 4093 f0) (b7 4093 ke) a4)))) (E (H NT)))))))))))))) (I PK (I PW a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8402758131:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (8402758131:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124863__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,11]⟩,⟨.or,[4,10]⟩,⟨.or,[12,13]⟩,⟨.or,[1,7]⟩,⟨.or,[5,6]⟩,⟨.and,[0,8]⟩,⟨.or,[3,13]⟩,⟨.and,[14,16]⟩,⟨.and,[15,18]⟩,⟨.or,[9,20]⟩,⟨.or,[17,19]⟩,⟨.and,[2,21]⟩,⟨.or,[21,22]⟩,⟨.not,[24]⟩,⟨.or,[23,25]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124863__k15_aux
open PEqualNP.Outside.V_meta_124863__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124863__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8402758131 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8402758131 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
