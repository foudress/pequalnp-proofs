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
namespace PEqualNP.Outside.V_meta_124980__k15_aux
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
def g4:ℕ:=9580529057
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
lemma cE:w8 (Fq.map (fun p=>(9580529057:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
abbrev uL:=29127
abbrev uM:=B 4094
abbrev uN:=0xfffff
abbrev uO:=0x1c01c7
abbrev uQ:=0x1c71c7
abbrev uR:=B 3966
abbrev uS:=0x84181
abbrev uT:=0x143046
abbrev uU:=0x7ffffffff
abbrev uV:=[(uL,7),(uO,7)]
abbrev uW:=0xb0002cb2c
abbrev uX:=B 2015
abbrev uY:=0x8e18e08d485381244d3cc34b3093882c72464c54835021410c0
abbrev uZ:=0x1c7007
abbrev vm:=0x84001
abbrev vn:=0x143006
abbrev vo:=0x3ffff
abbrev vp:=0x5d7017
abbrev vq:=0x94001
abbrev vr:=0x543016
abbrev vs:=0xffffffff
abbrev vt:=0xb80000bae
abbrev vu:=B 4091
abbrev vv:=B 4027
abbrev vw:=0xa8002aaaa
abbrev vx:=0x8e18d68547d34d24d14d04cf58e58d50c34b5094c73851c41431425010c0
abbrev vy:=B 4031
abbrev vz:=[(uL,7),(uO,7),(uZ,6)]
abbrev vA:=0xb8002eb80
abbrev vB:=B 4063
abbrev vC:=0x8e186081f8d48538124d14ce50d7cc34b2c94c84c74463c22c1240
abbrev vD:=0xb8002ebae
abbrev vE:=0x2000241a0
abbrev vF:=0x98000aa0e
abbrev vG:=0xfffffffffffffff
abbrev vH:=[(uW,9),(vt,9),(vw,9),(vA,9)]
abbrev vI:=0x84210
abbrev vJ:=0x8c631
abbrev vK:=0xe8003aeba
abbrev vL:=0x8a040e288102
abbrev vM:=0xeba03aeba
abbrev vN:=0x23a0304a0
abbrev vO:=0xc8000aa1a
abbrev vQ:=0xfffffffffffffffffffffffff
abbrev vR:=0x25965
abbrev vS:=0x24121
abbrev vT:=0x269a6
abbrev vU:=B 2047
abbrev vV:=0x260269a6
abbrev vW:=B 2043
abbrev vX:=0x220241a0
abbrev vY:=0x4002806
abbrev vZ:=0x2e02eb80
abbrev v4:=B 2031
abbrev v5:=0x75965164e68d34b6486476c53c2241
abbrev v6:=B 3839
abbrev v7:=0x279e7
abbrev wc:=B 3835
abbrev wd:=0x241a1
abbrev we:=0xfffffffff
abbrev wf:=0xb2c02cb00
abbrev wg:=0x86075b84f6ce8cd84c30b7492488077466c56823c1240
abbrev wh:=0x71c01c0
abbrev wi:=B 4093
abbrev wj:=0x3080180
abbrev wk:=0x4140040
abbrev wl:=0x13013013
abbrev wm:=0x134d3013
abbrev wn:=B 4015
abbrev wo:=0x13090001
abbrev wp:=0x443012
abbrev wq:=0xaaa02aa80
abbrev wr:=0x2cb2c
abbrev wt:=0x24120
abbrev wu:=0x980026980
abbrev wv:=0x9a6026980
abbrev ww:=B 3965
abbrev wx:=0x22024180
abbrev wy:=0x984002800
abbrev wz:=0xbae02eb80
abbrev wA:=0x22a024180
abbrev wB:=0x98400aa00
abbrev wC:=0xffffffffffffffff
abbrev wD:=[(vZ,9),(wf,9),(wq,9),(wv,9)]
abbrev wE:=0x3cf00f
abbrev wF:=0x34b00e
abbrev wG:=0x7ffffff
abbrev wH:=0xac0aeb000
abbrev wI:=0xb80b8002e
abbrev wJ:=0xb4002d02d
abbrev wK:=0x8e081e8d485381278f78d50c4483c71c61c53420c14c0
abbrev wL:=0xbc0bef02f
abbrev wM:=0x2000a4021
abbrev wN:=0x9c0b4b00e
abbrev wO:=0xfffffffffffffffffffff
abbrev wP:=[(wH,9),(wI,9),(wJ,9)]
abbrev wQ:=0xec0efb03b
abbrev wR:=B 2039
abbrev wS:=0x44e34c2052c21811c0
abbrev wT:=0x26026026
abbrev wU:=0x270279c0
abbrev wV:=0x75965164e68d34b648647605302181
abbrev wW:=0x130134d3
abbrev wX:=0x13010481
abbrev wY:=0x27027027
abbrev wZ:=0x75c69961169064d64c44a3876466453443423411c0
abbrev xA:=0x270279e7
abbrev xB:=0x230241a1
abbrev xC:=0x4003846
abbrev xD:=0x7fffffffffffffff
abbrev xE:=[(vV,9),(v7,9),(wU,9),(wY,9)]
abbrev xF:=0x2db6d
abbrev xG:=B 3838
abbrev xH:=0x2ebae
abbrev xI:=B 2045
abbrev xJ:=0x9800269a6
abbrev xK:=B 3967
abbrev xL:=B 3963
abbrev xM:=[(xH,9),(xJ,9),(uW,9),(vw,9)]
abbrev xN:=79059
abbrev xO:=0x40e288102
abbrev xP:=B 4030
abbrev xQ:=0x32c80cb2
abbrev xR:=B 2046
abbrev xS:=0x7197585d35d058d4cc2872c6101140
abbrev xT:=0x70001c7
abbrev xU:=0x71c01c7
abbrev xV:=0x3080181
abbrev xW:=0x4140046
abbrev xX:=[(uO,7),(xT,7)]
abbrev xY:=0x269809a6
abbrev xZ:=0x7585d22c6140
abbrev x3:=0x5c05d7
abbrev yA:=0x80581
abbrev yB:=0x540056
abbrev yC:=0xd80db6
abbrev yD:=0x34d00d34
abbrev yE:=0x75c71a69771659475170f68e5cc50b38a589506305304283182100
abbrev yF:=0xe380380
abbrev yG:=0xe38038e
abbrev yH:=B 3837
abbrev yI:=0xa080180
abbrev yJ:=0x430020e
abbrev yK:=0x36d80036
abbrev yL:=0x36d80db6
abbrev yM:=0x320805a0
abbrev yN:=0x4d00816
abbrev yO:=[(xQ,9),(xY,9),(yC,9),(yD,8),(yK,8)]
abbrev yP:=0x1084210
abbrev yQ:=0x1294631
abbrev yR:=0x5d75d7
abbrev yS:=0x94581
abbrev yT:=0x543056
abbrev yU:=0x36db6
abbrev yV:=0x345a0
abbrev yW:=0x170005d7
abbrev yX:=0x134c04d3
abbrev yY:=0x15540555
abbrev yZ:=0x69659459271168f60e58c50b38a489285304103182
abbrev y3:=0x175c05d7
abbrev y4:=0x13080581
abbrev y5:=0x4540056
abbrev zA:=[(x3,8),(xU,8),(yW,8),(yX,8),(yY,8)]
abbrev zB:=0x118c631
abbrev zC:=B 3903
abbrev zD:=B 3775
abbrev zE:=B 3007
abbrev zF:=0x59440e102
abbrev zG:=0x69965869164e60c2c72c51822c1200
abbrev zH:=0x17017017
abbrev zI:=0x71a69969871461361048e48d68c348307686684501200
abbrev zJ:=0x15555015
abbrev zK:=0x69869659471151068f50e48c60b589508486405304103182
abbrev zL:=0x4d3013
abbrev zM:=0x71c0007
abbrev zN:=0x7007007
abbrev zO:=0x698688647606302341380
abbrev zP:=0x71c7000
abbrev zQ:=0x69965851351248e50d4cc6886476065024c1480
abbrev zR:=0x175d7017
abbrev zS:=0x13094001
abbrev zT:=0x4543016
abbrev zU:=[(zH,8),(zJ,8),(uZ,6),(zL,6),(wl,6),(zM,6),(zN,6),(zP,6)]
abbrev zV:=0x8421084210
abbrev zW:=0x9ce739ce31
abbrev zX:=0x70071c7
abbrev zY:=0x69969164b387605182301
abbrev zZ:=0x4d34d3
abbrev Ai:=0x59440e288102
abbrev Aj:=0x134d34d3
abbrev Ak:=0x13090481
abbrev Al:=0x443052
abbrev Am:=0xffffffffffffff
abbrev An:=[(zZ,9),(wW,8),(yX,8)]
abbrev Ao:=B 4029
abbrev Ap:=0x71c71c0
abbrev Aq:=0x51238c608647686382341300
abbrev Ar:=B 4079
abbrev As:=[(xT,7),(wh,6),(zM,6)]
abbrev At:=95703
abbrev Au:=0x35d75
abbrev Av:=0x34521
abbrev Aw:=0x15015555
abbrev Ax:=0x71168b38a605304182
abbrev Ay:=0x44e34c1c62052c2181040
abbrev Az:=0x238e3
abbrev AA:=0x44e34c2c82051421811c0
abbrev AB:=[(vR,6),(vT,6),(uL,6),(Az,6)]
abbrev AC:=0x69969144e64d64c64b6084472c66053423411c0
abbrev AD:=0x170175d7
abbrev AE:=0x13014581
abbrev AF:=0x4003056
abbrev AG:=[(At,8),(yW,8),(zH,8),(wW,8),(Aw,8),(zX,8)]
abbrev AH:=0x21084210
abbrev AI:=0x2318c631
abbrev AJ:=0x175d75d7
abbrev AK:=0x13094581
abbrev AL:=0x4543056
abbrev AM:=[(yR,10),(y3,10),(zR,10),(wW,9),(zX,9)]
abbrev AN:=[(Aj,10),(zJ,9),(zH,9),(uQ,9)]
abbrev AO:=0x94a51
abbrev AP:=[(Ap,9),(wm,9),(xU,9),(wW,9)]
abbrev AQ:=0x94a52
abbrev AR:=[(AD,10),(y3,10),(zR,10),(uQ,9),(zZ,9),(wW,8),(yY,8),(zJ,8)]
abbrev AS:=0x9ce7294631
abbrev AT:=0x965965
abbrev AU:=0x8e38e3
abbrev AV:=0xa00a1
abbrev AW:=0x843842
abbrev AX:=0x9c09e7
abbrev AY:=0x9e79e7
abbrev AZ:=0xa41a1
abbrev A6:=0x943846
abbrev A7:=[(uQ,9),(AT,8),(AX,8),(v7,8)]
abbrev Ba:=0x8c630
abbrev Bb:=0x50c4485c61c53424c0
abbrev Bc:=0xdf7df7
abbrev Bd:=0xb45a1
abbrev Be:=0xd43856
abbrev Bf:=0x7ffffffffffffffffffffffff
abbrev Bg:=B 4092
abbrev Bh:=B 4090
abbrev Bi:=B 4089
abbrev Bj:=B 4085
abbrev Bk:=[(uQ,8),(Az,7),(vT,7)]
abbrev Bl:=0x9e7027
abbrev Bm:=B 1983
abbrev Bn:=0x36db6036
abbrev Bo:=0x7597585d245040e44a4083873464c5584502481140
abbrev Bp:=B 4087
abbrev Bq:=0x5d150c5c84471c61c53424c0
abbrev Br:=0x279e7027
abbrev Bs:=0x230a4021
abbrev Bt:=0x4943006
abbrev Bu:=0xcf3033
abbrev Bv:=B 1023
abbrev Bw:=0x5d65d459058e50c4484071c61c53441024c0
abbrev Bx:=0x71a65861451369261050d68c608487606184481600
abbrev By:=0x37037037
abbrev Bz:=0x33034021
abbrev BA:=0x4003016
abbrev BB:=0x3fffffffffffff
abbrev BC:=0x71c7007
abbrev BD:=0x6996584ce48d50c6886476064825014c0
abbrev BE:=0x279e7000
abbrev BF:=0x75a69975869775351261148e44d48c7485c7446382341300
abbrev BG:=[(BC,9),(BE,8),(wY,8)]
abbrev BH:=0x134d3000
abbrev BJ:=0x134d34c0
abbrev BK:=0x13090480
abbrev BL:=0x443040
abbrev BM:=0x175c05c0
abbrev BN:=0x33cf3033
abbrev BO:=0x330b0021
abbrev BP:=0xc43012
abbrev BQ:=0x16596000
abbrev BR:=0x16596580
abbrev BS:=0x12094580
abbrev BT:=0x4502000
abbrev BU:=0x35035035
abbrev BV:=0x75a7596586165134d16504ce50d34c68a508387205684502380
abbrev BW:=0x238e3000
abbrev BX:=0x32c80032
abbrev BY:=0x37df7037
abbrev BZ:=0x330b4021
abbrev B6:=0x4d43016
abbrev B7:=B 1919
abbrev B8:=B 1791
abbrev B9:=[(By,9),(Bu,8),(yK,8)]
abbrev Ca:=[(Bn,9),(BN,9),(Bl,8),(wY,8),(BU,7),(BW,6),(BX,6)]
abbrev Cb:=0x421084210
abbrev Cc:=0x529394a31
abbrev Cd:=B 4078
abbrev Ce:=0x31c71
abbrev Cf:=0x35000d75
abbrev Cg:=0x15000555
abbrev Ch:=0x15015015
abbrev Ci:=0x71169060e40c68b6084062c52c4182200
abbrev Cj:=0x34000d34
abbrev Ck:=0x35035d75
abbrev Cl:=0x31034521
abbrev Cm:=0x4001854
abbrev Cn:=[(Aw,8),(vR,7)]
abbrev Co:=[(Au,8),(vR,7),(Ce,7),(Cf,7),(Cg,6),(Ch,6),(Cj,6)]
abbrev Cp:=0x4e7394a51
abbrev Cq:=0x260009a6
abbrev Cr:=[(vT,7),(Cq,7)]
abbrev Cs:=0x270009e7
abbrev Ct:=0x75a75965875169064e60c2872852c41822c1200
abbrev Cu:=[(vV,9),(Cs,8),(v7,8)]
abbrev Cv:=0x26026980
abbrev Cw:=0x4002800
abbrev Cx:=[(vT,7),(Cq,7),(Cv,6)]
abbrev Cy:=0x269a6980
abbrev Cz:=0x5d45d365174e68d68b6487475c55024c1
abbrev CA:=0x9e79c0
abbrev CB:=0x279e79c0
abbrev CC:=0x230a4180
abbrev CD:=0x4943840
abbrev CE:=[(Cy,9),(BE,8),(CA,8)]
abbrev CF:=0x230238e3
abbrev CG:=0x70071c0
abbrev CH:=0x69969869164d64b3884473066053421c0
abbrev CI:=0x25025940
abbrev CJ:=[(wY,8),(v7,8),(zN,7),(CF,7),(wT,6),(CG,6),(CI,6),(Cv,6)]
abbrev CK:=0x9ce7394a31
abbrev CL:=0x65168b387605182301
abbrev CM:=0x269a6026
abbrev CN:=0x7597585d244e4483873464c5502481140
abbrev CO:=0x9a69a6
abbrev CP:=0x9a6980
abbrev CQ:=0x965025
abbrev CR:=[(CA,8),(v7,8),(CP,7),(uZ,6),(CQ,6),(vT,6)]
abbrev CS:=0x2739ca31
abbrev CT:=0x269a6000
abbrev CU:=0x279e79e7
abbrev CV:=0x230a41a1
abbrev CW:=0x4943846
abbrev CX:=B 4083
abbrev CY:=B 4075
abbrev CZ:=[(CB,10),(xA,10),(CM,9),(uQ,9)]
abbrev C0:=0x94a31
abbrev C1:=[(zX,9),(BE,9),(CO,9),(vV,9)]
abbrev C2:=[(Br,10),(CB,10),(AY,10),(xA,10),(Cy,9),(BC,9),(zP,7),(CT,7)]
abbrev C3:=0xa52528c631
abbrev C4:=0xcf3cf3
abbrev C5:=0x59440e50c44a2885c61c53441024c0
abbrev C6:=0x33cf3
abbrev C7:=0x31031c71
abbrev C8:=0x33033cf3
abbrev Da:=0x330304a1
abbrev Db:=[(C6,8),(wW,7),(CF,7),(C7,7)]
abbrev Dc:=0x33cf3cf3
abbrev Dd:=0x330b04a1
abbrev De:=0xc43852
abbrev Df:=[(C4,10),(BN,9),(C8,9),(xQ,8)]
abbrev Dh:=0x94630
abbrev Di:=0x34034d34
abbrev Dj:=0x35035d40
abbrev Dk:=[(Ch,7),(Au,7),(Di,7),(Dj,7),(vR,6),(Ce,6),(CI,6)]
abbrev Dl:=0x4e7394a52
abbrev Dm:=B 3071
abbrev Dn:=0xc71c71
abbrev Do:=0x5905cf58e30b40a489408385283102200
abbrev Dp:=0x35d75d75
abbrev Dq:=0x4d41854
abbrev Dr:=[(Ck,10),(Dn,8),(yY,7),(zJ,7),(yD,7)]
abbrev Ds:=0x139ce50
abbrev Dt:=0x32032cb2
abbrev Du:=0x36036db6
abbrev DA:=0x320345a0
abbrev DB:=0x4002816
abbrev DC:=[(Dt,7),(Di,7),(vT,6),(Cj,6),(Cv,6)]
abbrev DD:=0x1294a31
abbrev DE:=0x36db6d80
abbrev DF:=0x5d45d365171074e68d68b70a6487475c55845024c1
abbrev DG:=0x37df7df7
abbrev DH:=0x330b45a1
abbrev DI:=0x4d43856
abbrev DJ:=0xfffffffffffffffffffffffffffffffffffffff
abbrev DK:=[(BY,11),(AY,10),(Ck,10),(vV,9),(xQ,9)]
abbrev DL:=0x139ca51
abbrev DM:=[(Dc,11),(Dp,11),(BY,11),(yL,10),(AY,10),(vV,9),(Bn,9),(C8,9),(DE,9)]
abbrev DN:=0x108421084210
abbrev DO:=0x139ce7294631
abbrev DP:=0xe40039e79
abbrev DQ:=B 3039
abbrev DR:=0x8e28a07de45040e34c2881c62052c42431021c11c0
abbrev DS:=B 3055
abbrev DT:=0x7196584d048d58c4845814c0
abbrev DU:=0x659019019
abbrev DV:=0x69a69a000
abbrev DW:=0x6db6db01b
abbrev DX:=0x21b090001
abbrev DY:=0x4c064b01a
abbrev DZ:=0xffffffffffffffffffffffff
abbrev EA:=[(wm,9),(DU,9),(DV,9)]
abbrev EB:=0xcb2cb2
abbrev EC:=B 3063
abbrev ED:=B 3582
abbrev EE:=0xb04a1
abbrev EF:=[(EB,9),(zZ,9),(Bu,9),(Dn,8)]
abbrev EG:=0x94631
abbrev EH:=B 3067
abbrev EI:=0x16016580
abbrev EJ:=0x12014580
abbrev EK:=0x4002000
abbrev EL:=16383
abbrev EM:=0x32032c80
abbrev EN:=0x36036d80
abbrev EO:=B 3069
abbrev EP:=0x32034580
abbrev EQ:=0x37037df7
abbrev ER:=0x330345a1
abbrev ES:=0x4003856
abbrev ET:=[(Ck,10),(C6,9),(zH,9),(EN,8)]
abbrev EU:=0x9ca51
abbrev EV:=0x32cb2
abbrev EW:=[(vV,9),(EV,7)]
abbrev EX:=0x175d7000
abbrev EY:=[(BC,9),(zH,8),(EX,8)]
abbrev EZ:=0x75d00075d
abbrev E7:=0x8a189e89b8998568147936d238d40a3493883060c1
abbrev E8:=[(zN,7),(Ch,7),(EI,6),(CG,6),(uL,6),(xN,6)]
abbrev E9:=0x2739ce52
abbrev Fw:=0xf3c03cf00
abbrev Fx:=0x8e28a18a08dd89b8d98987516cf84d80c34b40a3093887476c64443c22c1240
abbrev Fy:=[(zX,8),(zH,7),(wW,7),(Aw,7)]
abbrev Fz:=0xd00d34d
abbrev FA:=0x6d86d769361249148f4ce38d5cc2c92072c6305303342081440
abbrev FB:=0xe00e38e
abbrev FC:=0x6996d168f3ce68d68c64b2c94484473461c52430c23c1040
abbrev FD:=0xf00f3cf
abbrev FE:=0xb004181
abbrev FG:=0x400b24e
abbrev FH:=[(zX,8),(Fz,7),(FB,7)]
abbrev FI:=0x1f01f7df
abbrev FJ:=0x1b014581
abbrev FK:=0x400b25e
abbrev FL:=[(AD,9),(FD,9)]
abbrev FM:=0x175d75c0
abbrev FN:=0x13094580
abbrev FO:=0x4543040
abbrev FP:=0xcf3cc0
abbrev FQ:=0x33cf3cc0
abbrev FR:=0x330b0480
abbrev FT:=0xc43840
abbrev FU:=0x37df7dc0
abbrev FV:=0x330b4580
abbrev FW:=0x4d43840
abbrev FX:=[(DE,9),(FM,8),(FQ,8)]
abbrev FY:=0xb6db6d
abbrev FZ:=0xb49a4c
abbrev F0:=0x7fffffffffffff
abbrev F1:=0xe79e79
abbrev F2:=62415
abbrev F3:=0xd34034d
abbrev F4:=0x1d74075d
abbrev F5:=0x19000501
abbrev F6:=0x474025c
abbrev F7:=B 3070
abbrev Ga:=0x16016596
abbrev Gb:=B 2943
abbrev Gc:=0x4002016
abbrev Gd:=B 2815
abbrev Gf:=0x5d65914505ce38d58c38b38a4c8207406305304282181100
abbrev Gg:=0x32cb2032
abbrev Gh:=0x32cb2cb2
abbrev Gi:=0x320b04a0
abbrev Gj:=0xc02812
abbrev Gk:=[(EB,8),(Gg,7),(Dt,7)]
abbrev Gl:=0x16596016
abbrev Gm:=0x16596596
abbrev Gn:=0x4502016
abbrev Go:=[(BR,7),(Gl,7)]
abbrev Gp:=0x36db6db6
abbrev Gq:=0x320b45a0
abbrev Gr:=0x4d02816
abbrev Gs:=[(yL,9),(Bn,9),(Du,9),(DE,9),(Gh,9),(EB,8),(Gm,8)]
abbrev Gu:=0x4a518c631
abbrev Gv:=[(BC,7),(zH,7),(zJ,7),(Gl,7)]
abbrev Gw:=[(Bn,9),(zR,9),(Gg,7),(BU,7),(zJ,7),(zL,6),(wl,6),(BH,6)]
abbrev Gx:=0xa52939ce31
abbrev Gy:=0xf7d03d03d
abbrev Gz:=0x8e28e18de8db8d98978568147936d23cd0c1
abbrev GA:=[(uL,7),(xN,7)]
abbrev GB:=0xf0003cf
abbrev GE:=0x6d4513512489607503681200
abbrev GF:=B 3519
abbrev GG:=0xd00034d
abbrev GH:=0xd00d00d
abbrev GI:=0x6da6986cf6cd6886073c63433020c1380
abbrev GJ:=[(uL,7),(xT,7),(Fz,7),(CG,6),(zN,6),(GG,6),(GH,6)]
abbrev GK:=0x4e739ca52
abbrev GM:=B 4071
abbrev GN:=0x15555000
abbrev GO:=0x16016016
abbrev GP:=[(wm,8),(BC,8),(GN,6),(GO,6),(wl,6),(BH,6),(Ch,6),(BQ,6)]
abbrev GQ:=0x75d01d01d
abbrev GR:=0x8a189e89b8998568147936d23cd0c1
abbrev GS:=0x5d70005d7
abbrev GT:=0x13000581
abbrev GU:=0x5c4000056
abbrev GV:=0x5d7017017
abbrev GW:=0x3df7d
abbrev GX:=0x555015555
abbrev GY:=0x5d70175d7
abbrev GZ:=0x5c4003056
abbrev G0:=[(AD,10),(GS,9),(GV,9),(GX,9)]
abbrev G1:=0x1c00071c7
abbrev G2:=B 4062
abbrev Ha:=0x2c00002cb
abbrev Hb:=0x34000d00d
abbrev Hc:=0x3c000f3cf
abbrev Hd:=0x200004181
abbrev He:=0x1c000b24e
abbrev Hf:=[(uL,7),(Ha,6),(Hb,6)]
abbrev Hg:=0x6c001b6db
abbrev Hh:=0x3cf00f3c0
abbrev Hi:=0x7df01f7df
abbrev Hj:=0x21b014581
abbrev Hk:=0x5c400b25e
abbrev Hl:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev Hm:=[(EZ,10),(wW,9),(At,9),(GB,9),(zH,9)]
abbrev Hn:=0x139ce72
abbrev Ho:=[(EZ,10),(FD,10),(GQ,10),(wW,9)]
abbrev Hp:=0x9ca52
abbrev Hq:=[(GY,11),(EZ,10),(GQ,10),(FD,10),(Hc,10),(Hg,10),(GS,9),(GV,9),(Hh,9)]
abbrev Hr:=0x139ce5294a51
abbrev Hs:=0x3cf00f3cf
abbrev Ht:=0x20b004181
abbrev Hu:=0x1c400b24e
abbrev Hv:=0x3cf0003cf
abbrev Hw:=0x81f85e85c71b7198167d47936d240d349388407306103101
abbrev Hx:=[(Hv,10),(FD,10)]
abbrev Hy:=0xe38e00e
abbrev Hz:=0xf3cf00f
abbrev HA:=0xb084001
abbrev HB:=0x434b00e
abbrev HC:=[(BC,9),(Hy,8),(zP,7),(GH,7)]
abbrev HD:=0x94a30
abbrev HE:=0x3cf00f00f
abbrev HF:=0x85f6d98558147d37923cd0c1
abbrev HG:=0x86085f81e85c71b7196588167d47936d240d34c3093884073464844835025814c0
abbrev HH:=B 3583
abbrev HI:=0x2fbef
abbrev HJ:=0x1c70071c7
abbrev HK:=0x38e00e380
abbrev HL:=0x81f7db7da85985180c7cb6493876c66856423c1240
abbrev HM:=0x3c000f3c0
abbrev HN:=0x2c000b2cb
abbrev HO:=B 3711
abbrev HP:=B 3455
abbrev HQ:=[(Hv,9),(HJ,9),(zX,8),(HK,8),(HE,8),(HM,7),(HN,7)]
abbrev HR:=0x4e7294a31
abbrev HS:=[(Hv,10),(HE,10)]
abbrev HT:=0x6d83cc2467838027c1840
abbrev HU:=0xe00e380
abbrev HV:=0x38e000380
abbrev HW:=0x81f81b7da85985180e7cc6cb6486476866452421c0
abbrev HX:=[(FD,9),(Hh,9),(Hv,9),(zX,8),(HK,8),(xT,6),(CG,6),(HU,6),(HV,6),(uL,6),(zN,6),(GG,6),(GH,6)]
abbrev HY:=0x10842108421084210
abbrev HZ:=0x14a5294a529294631
abbrev Ia:=0xf00f3c0
abbrev Ib:=0xb004180
abbrev Ic:=0x400b240
abbrev Id:=[(GB,8),(Ia,8),(FB,8),(Fz,8),(zX,8)]
abbrev Ie:=0x7df0007df
abbrev If:=0x21b000581
abbrev Ig:=0x5c400025e
abbrev Ih:=[(FI,11),(Ie,11)]
abbrev Ii:=0x6db01b6db
abbrev Ij:=0x21b010481
abbrev Ik:=0x4c000b25a
abbrev Il:=[(Ii,11),(Hs,11)]
abbrev Im:=[(Hv,10),(EZ,10)]
abbrev In:=0x79e01e79e
abbrev Io:=[(GY,11),(In,11)]
abbrev Ip:=0x79e01e780
abbrev Iq:=0x8a18a085f89b89884f84c8098067c46c23c1240
abbrev Ir:=0x1e01e79e
abbrev Is:=0x1a014580
abbrev It:=0x400a21e
abbrev Iu:=0x5d70175c0
abbrev Iv:=0x1d01d01d
abbrev Iw:=0x69a01a680
abbrev Ix:=0x85f89b89884f84c7c97c66c43c1240
abbrev Iy:=[(Hs,11),(AD,9),(Ip,9),(EZ,9),(GQ,9),(Hg,8),(Ir,8),(Iu,8),(Iv,7),(wW,7),(Iw,7)]
abbrev Iz:=0x42108421084210
abbrev IA:=0x52949ce7294a50
abbrev IB:=[(C4,10),(C8,9),(Gh,9)]
abbrev IC:=0xbaeb80
abbrev ID:=0x38e380
abbrev IE:=0x38e38e
abbrev IF:=0x84180
abbrev IG:=0x30a20e
abbrev IH:=0xb6d02d
abbrev II:=0xbefbef
abbrev IJ:=0xb4ba4e
abbrev IK:=0x7ffffffffffffffffffffff
abbrev IL:=[(AY,10),(HI,9),(IC,8),(wE,7),(IH,7)]
abbrev IM:=0x139ca30
abbrev IN:=0xcc0cf3cf3
abbrev IP:=0xb80bae02e
abbrev IQ:=0xb4002db6d
abbrev IS:=0x200024121
abbrev IT:=0x940009a4c
abbrev IU:=0xb80b80bae
abbrev IV:=0x5d44d144e5cd5cc30b3882075064c53021814c0
abbrev IW:=0x8e18e08d48538124d148f50e44d3cc50b4894c82c72463853033421410c0
abbrev IX:=[(uW,7),(wJ,7),(xF,7),(vR,6)]
abbrev IY:=0x8e07de44e34c1c62052432c2181040
abbrev IZ:=0xb80baeb80
abbrev I9:=0x8e081f7de5d55d45135114cf50e5cc30b3c94483875465054c33421c0
abbrev Ja:=0x38038e380
abbrev Jb:=0x86081f85585280f80c7c97c65423c1240
abbrev Jc:=0x38038e00e
abbrev Jd:=0xb00b00b2c
abbrev Je:=0xb80baebae
abbrev Jf:=0x2000a41a0
abbrev Jg:=0x980b0aa0e
abbrev Jh:=B 3327
abbrev Ji:=[(vD,9),(IZ,9),(CO,8),(Ja,7),(uW,7),(Jc,7),(Jd,7)]
abbrev Jj:=0x4e739ca31
abbrev Jk:=0xe80ebaeba
abbrev Jl:=0x8a059440e288102
abbrev Jm:=0xb2c000b00
abbrev Jn:=0xa8002aa80
abbrev Jo:=0x2c02cb00
abbrev Jp:=[(HV,7),(Jm,7),(Jn,6),(wu,6),(HU,6),(Jo,6),(Cv,6)]
abbrev Jq:=0x4e739ce52
abbrev Jr:=[(HK,8),(wv,7),(HU,6),(HV,6),(Cv,6)]
abbrev Js:=0x139ce51
abbrev Jt:=0x8df75934b3c9388447
abbrev Ju:=0xbae000b80
abbrev Jv:=[(vA,9),(Ju,8)]
abbrev Jw:=0x38000e380
abbrev Jx:=0x86085f84f84c8098067c23c1240
abbrev Jy:=0x38e00e000
abbrev Jz:=[(HK,8),(wf,8),(wv,7),(HU,6),(Jo,6),(HV,6),(Cv,6),(Jw,6),(Jy,6)]
abbrev JA:=0x139ce739ca31
abbrev JB:=0xfbe03ef80
abbrev JC:=0x23a034580
abbrev JD:=0xd8400aa00
abbrev JE:=[(zN,7),(CG,7),(Aw,7),(xT,6),(Cg,6)]
abbrev JF:=0x139ca52
abbrev JG:=[(vT,7),(EV,7)]
abbrev JH:=0x79e000780
abbrev JI:=B 3581
abbrev JJ:=0xe8003ae80
abbrev JK:=0x37037dc0
abbrev JL:=0x33034580
abbrev JM:=0x4003840
abbrev JN:=0x3ffffffffffff
abbrev JO:=0x3e03ef80
abbrev JP:=0xf3c03c000
abbrev JQ:=B 3579
abbrev JR:=0x238e3023
abbrev JS:=0x75c6585d35d25d15d034c4ca4874462851441811c0
abbrev JT:=[(Bu,9),(JR,8)]
abbrev JU:=0xeba03ae80
abbrev JV:=0x8e18df75c8db8d98d88978567d36d24503cd3cc2ca2c52842411c0
abbrev JW:=0x79e01e000
abbrev JX:=0x8a18a085f81c7da8198988548137d261040f48e48d7086c74063c2381340
abbrev JY:=0xf3c000f00
abbrev JZ:=B 2559
abbrev J0:=B 1535
abbrev J1:=[(Fw,10),(wz,10),(JH,9),(JJ,9),(JO,9)]
abbrev J2:=[(Ip,10),(wz,10),(JP,9),(JJ,9),(JO,9)]
abbrev J3:=[(Ip,10),(Fw,10),(JU,10),(wz,10),(vA,9),(JO,9),(JW,8),(Ju,8),(JY,8)]
abbrev J4:=0x139ce528c631
abbrev J5:=0x8df75934b40a3c9388447
abbrev J6:=[(Fw,10),(wz,10)]
abbrev J7:=B 4077
abbrev J8:=0x170175c0
abbrev J9:=[(J8,8),(wW,8),(CG,7),(GO,6),(wl,6),(xT,6),(Cg,6)]
abbrev Ka:=[(Ip,10),(Fw,10)]
abbrev Kb:=[(JU,10),(wz,10)]
abbrev Kc:=[(wz,10),(Ip,9),(Fw,9),(Iw,7)]
abbrev Kd:=0x9c630
abbrev Ke:=0x3cf3cf
abbrev Kf:=0x34b24e
abbrev Kg:=0x3c03cf3c0
abbrev Kh:=0x1c01c7007
abbrev Ki:=0x8157cf4ce783482301
abbrev Kj:=0x3c03cf00f
abbrev Kk:=0x200084001
abbrev Kl:=0x1c034b00e
abbrev Km:=0xffffffffffff
abbrev Kn:=0x3c03cf
abbrev Ko:=0x1c71c0
abbrev Kp:=0x3cf3c0
abbrev Kq:=0x34b240
abbrev Kr:=0x3c03c03c0
abbrev Ks:=0x1c01c01c7
abbrev Kt:=0x38038038e
abbrev Ku:=0x1c01c71c0
abbrev Kv:=0x2c02c000b
abbrev Kw:=0x3c03cf3cf
abbrev Kx:=0x200084181
abbrev Ky:=0x1c034b24e
abbrev Kz:=B 3935
abbrev KA:=[(Kj,9),(F2,7),(uQ,7),(Kn,7),(Kp,7),(Ja,7),(HM,7),(Kr,7),(HN,7),(Ks,7),(Kt,7),(IE,7),(Ku,7),(uZ,6),(Ha,6),(Kv,6)]
abbrev KB:=0x84210842108421084210
abbrev KC:=0xa52939ce739ce739ce71
abbrev KD:=0x6c06db6db
abbrev KE:=0xf7d03df40
abbrev KF:=B 3551
abbrev KG:=0x78001e780
abbrev KH:=0x21a014580
abbrev KI:=0x58400a200
abbrev KJ:=[(Iw,9),(HK,9),(KG,9),(JW,9)]
abbrev KK:=B 3567
abbrev KL:=0xb2c02c000
abbrev KM:=[(vZ,9),(wq,9),(HV,7),(KL,7)]
abbrev KN:=0x9ce31
abbrev KO:=0xf00000f3c
abbrev KP:=0xe38000e38
abbrev KQ:=0xb2c000b2c
abbrev KR:=0x85d8db81a8d485381274e6cd68c4cb4895082c72464c55034821410c0
abbrev KS:=0xd34000d34
abbrev KT:=0x8e08dc8d188f80e74c68b38a709686305304283182100
abbrev KU:=0xf3c000f3c
abbrev KV:=0x238000520
abbrev KW:=0xd04000a1c
abbrev KX:=[(KO,9),(KP,9),(KQ,9),(KS,8)]
abbrev KY:=0xbae000bae
abbrev KZ:=0x89f719287101
abbrev K0:=0xfbe000fbe
abbrev K1:=0x23a0005a0
abbrev K2:=0xd84000a1e
abbrev K3:=0xfbefbe000
abbrev K4:=B 3575
abbrev K5:=0x8e28a189f75c75b6d98977d68d58148535914d05cf50e54d5cb58a5495084c74454043c3382341
abbrev K6:=0x3c000f3c
abbrev K7:=[(KQ,9),(KS,9),(K6,9),(KP,9),(KO,9)]
abbrev K8:=0xbef02f
abbrev K9:=0xa4021
abbrev La:=0xb4b00e
abbrev Lb:=0x38038e38e
abbrev Lc:=0xa80aaaa80
abbrev Ld:=0x8df8d78d68558545d37d24d15d050f54e44c50b2c93873c42c22411c0
abbrev Lf:=0xb0002cb00
abbrev Lg:=B 4061
abbrev Lh:=B 4059
abbrev Li:=B 4055
abbrev Lj:=[(vD,10),(IU,10),(IP,10),(Lb,10),(Lc,9)]
abbrev Lk:=0x128c631
abbrev Ll:=[(IZ,10),(IP,10),(uW,9),(vt,9),(vw,9)]
abbrev Lm:=[(IU,10),(IP,10),(Ja,9),(uW,9),(Jw,7),(Lf,7),(Jc,7),(vw,7),(Lc,7)]
abbrev Ln:=0x14a529494a31
abbrev Lo:=0xec003befb
abbrev Lp:=B 3807
abbrev Lq:=0x2c02cb2c
abbrev Lr:=0x75b6da7596d865469361265168f60e4cb4895082c72464c55034821410c0
abbrev Ls:=0x2d000b6d
abbrev Lu:=0x2d02d02d
abbrev Lv:=0x75c6da6d965861169064f44d64c3ca3876466453443430811c0
abbrev Lw:=0x2d02db40
abbrev Lx:=0x25025965
abbrev Ly:=0x69875030b68a385604200
abbrev Lz:=0x2d02db6d
abbrev LA:=0x29024121
abbrev LB:=0x4009a4c
abbrev LC:=[(xF,8),(Lq,8),(Ls,8),(Lu,8),(Lw,8),(Lx,8)]
abbrev LD:=0x2e02ebae
abbrev LE:=0x7596d86137515cf44e68d68b509388207605483302181
abbrev LF:=0x2f02fbef
abbrev LG:=0x2b0241a1
abbrev LH:=0x400ba4e
abbrev LI:=[(FD,10),(xA,10),(Lz,10),(LD,10),(wU,9),(xF,8),(GB,8),(Lu,8),(Lw,8)]
abbrev LJ:=0x139ce728c631
abbrev LK:=B 3831
abbrev LL:=0xe80ebae80
abbrev LM:=B 3951
abbrev LN:=0xdb6d80db6
abbrev LO:=0xd84d00816
abbrev LP:=0xdb6db6036
abbrev LQ:=B 3959
abbrev LR:=0xebaebae80
abbrev LS:=[(wY,9),(zX,9),(v7,9),(vV,9),(wU,9)]
abbrev LT:=0xc80cb2
abbrev LU:=[(zZ,9),(Bu,9),(Az,7),(LT,7)]
abbrev LV:=0xdf7037
abbrev LW:=0xb4021
abbrev LX:=0xd43016
abbrev LY:=0x15540540
abbrev LZ:=[(J8,8),(BJ,8),(CG,7),(wh,6),(LY,6),(GN,6),(BH,6),(BQ,6)]
abbrev L0:=0x9ce739ca31
abbrev L1:=0xdb6036
abbrev L2:=0xdb6db6
abbrev L3:=0xb45a0
abbrev L4:=0xd02816
abbrev L5:=[(LV,10),(Aj,10),(zX,9),(xU,9)]
abbrev L6:=0x9ce52
abbrev L9:=[(AY,10),(C4,10),(BN,10),(xA,10),(FM,10),(Cy,9),(L2,9),(yL,9)]
abbrev Ma:=0x9ce7294a52
abbrev Mb:=B 3999
abbrev Mc:=0x8de7582c6140
abbrev Md:=B 4023
abbrev Me:=0x8a185d8db6d97588968148538d240e40c40b38a3493081430c1140
abbrev Mf:=0x58400a21e
abbrev Mg:=0x1f7df7df
abbrev Mh:=0x1b094581
abbrev Mi:=0x474b25e
abbrev Mj:=0x1b01b6db
abbrev Mk:=0x1b010481
abbrev Ml:=0x6db01b6c0
abbrev Mm:=0x2cb0002cb
abbrev Mn:=0x8a189e89b8998567936d23cd0c1
abbrev Mo:=[(Mj,9),(Ml,9),(Mm,8),(DU,8),(wW,8)]
abbrev Mp:=0xaebaeb02b
abbrev Mq:=0x8e27de75c6585d55d35d25d15d034c54a4c94874462851442431811c0
abbrev Mr:=0x9809a6
abbrev Ms:=[(Du,9),(vV,8),(Mr,7),(LT,7),(CM,7),(Gg,7),(Dt,7),(Di,7),(Gl,7)]
abbrev Mt:=0x139ce739ce51
abbrev Mu:=0x7596d85cf50c34b3093884475c64c54835025c1
abbrev Mv:=0xbae02ebae
abbrev Mw:=0x22a0241a0
abbrev Mx:=0x98400aa0e
abbrev My:=0x81f85d8dc71b7198588167d47536d238d40c30b3493884071441031010c0
abbrev Mz:=0x38e00e38e
abbrev MA:=0x2a000aaa
abbrev MB:=[(wz,10),(vD,9),(KY,9),(Mz,9),(vV,7),(FB,7),(MA,6)]
abbrev MC:=0x52738c630
abbrev MD:=[(KY,10),(LD,10)]
abbrev ME:=[(vD,10),(KY,10)]
abbrev MF:=[(LD,10),(KY,10)]
abbrev MG:=[(wz,10),(vD,9),(KY,9),(vV,7)]
abbrev MH:=0xbaebaeb80
abbrev MI:=0x6db01b
abbrev MJ:=B 4086
abbrev MK:=0xb0002cb
abbrev ML:=0xb00b2cb
abbrev MM:=0xb000081
abbrev MN:=0xb2cb00b
abbrev MO:=0x2c02cb00b
abbrev MP:=0x85f8558547d379254f7ce3cd48c483782301
abbrev MQ:=0x2cb2c000b
abbrev MR:=0x6c06db01b
abbrev MS:=0x85f7de85c71b7d65957906cd54c103
abbrev MT:=[(MR,9),(wm,7),(MQ,7),(DU,7)]
abbrev MU:=0x9ce71
abbrev MV:=0xe80eba03a
abbrev MW:=[(zR,9),(BN,8)]
abbrev MX:=[(Au,7),(Aw,7),(Lx,7),(Cf,7),(C7,7),(Di,7),(BU,7),(Dj,7)]
abbrev MY:=0x8c6318c631
abbrev MZ:=0xb6d02db40
abbrev M0:=[(Lq,7),(Lu,7),(Fz,7),(Lx,7),(xF,7),(CI,6),(Jo,6),(GG,6)]
abbrev M1:=0x94a518c631
abbrev M2:=0x1d01d75d
abbrev M3:=0x19014501
abbrev M4:=0x400925c
abbrev M5:=[(Iv,7),(Fz,7)]
abbrev M6:=0x75d01d740
abbrev Na:=0xf7d03df7d
abbrev Nb:=0x239034521
abbrev Nc:=0xd44009a5c
abbrev Nd:=[(Gy,10),(Ck,9),(Fw,9),(MZ,9),(Lz,9),(IQ,9),(DP,9),(EZ,9),(GQ,9),(KU,9),(M2,8),(M6,8)]
abbrev Nf:=0x842108421084210
abbrev Ng:=0x9ce5294a5294a51
abbrev Nh:=0xe00038e
abbrev Ni:=0xf3c000f
abbrev Nj:=0x3cf3c000f
abbrev Nk:=0x20b080001
abbrev Nl:=0x1c434000e
abbrev Nm:=0x3cf3c03cf
abbrev Nn:=0x20b080181
abbrev No:=0x1c434024e
abbrev Np:=[(Hv,9),(Nj,8),(xU,7)]
abbrev Nq:=0x6c06c06db
abbrev Nr:=0x7df7c07df
abbrev Ns:=0x21b080581
abbrev Nt:=0x5c474025e
abbrev Nu:=0x3fffffffffffffffffffffffffffffffffffff
abbrev Nv:=[(Nm,10),(EZ,9),(y3,8),(Nq,8)]
abbrev Nw:=0x9e79e79e7
abbrev Nx:=0x9c4943846
abbrev Ny:=0xfffffffffffffffffffffffffffffffffff
abbrev Nz:=0xac002baeb
abbrev NA:=0x34d00034d
abbrev NB:=0xbef02fbef
abbrev NC:=0x22b0241a1
abbrev ND:=0x9c400ba4e
abbrev NE:=[(xA,10),(LD,10),(Hv,10),(Nz,10),(wz,10),(NA,9),(KQ,9),(FD,9),(Hh,9),(IQ,9)]
abbrev NF:=0x2108421084210
abbrev NH:=0x2739ce7294a52
abbrev NI:=[(vV,8),(uL,7),(vR,7),(CF,7),(wY,7)]
abbrev NJ:=0x1294a51
abbrev NK:=[(xA,10),(Ck,10)]
abbrev NL:=[(xA,10),(Du,10)]
abbrev NM:=[(xA,10),(AD,10)]
abbrev NN:=[(Ck,9),(Du,9),(v7,8),(C6,8),(zX,8),(zH,7),(Au,7),(Cs,7)]
abbrev NO:=0x9ce7294a31
abbrev NP:=0xbefbef02f
abbrev NQ:=0x22b0a4021
abbrev NR:=0x9c4b4b00e
abbrev NS:=[(wE,7),(BC,7)]
abbrev NT:=0x3cf3cf000
abbrev NU:=0x34d00d00d
abbrev NV:=0x3cf3cf00f
abbrev NW:=0x20b084001
abbrev NX:=0x1c434b00e
abbrev NY:=[(Hz,9),(HE,9),(Nj,9),(Kj,9),(NT,8),(BC,7),(NU,7),(MO,7)]
abbrev NZ:=0x9ce728c631
abbrev Oa:=0x2fbef02f
abbrev Ob:=0x2b0a4021
abbrev Oc:=0x4b4b00e
abbrev Od:=[(Br,10),(Hz,10)]
abbrev Oe:=0x9e79e7027
abbrev Of:=0x9c4943006
abbrev Og:=0xbaebae000
abbrev Oh:=0x8e08dd8dc85b8598588167555546d37d27517506cf6cd6cc5c45424413c0
abbrev Oi:=0xac0aeb02b
abbrev Oj:=0x38e38e00e
abbrev Ok:=0xb6d02d000
abbrev Ol:=0xb6d02d02d
abbrev Om:=0x2db6d02d
abbrev On:=0x29024021
abbrev Oo:=0x4b4900c
abbrev Op:=0xf3c03cf
abbrev Oq:=0xb080181
abbrev Os:=0x434024e
abbrev Ot:=[(xU,8),(F3,8)]
abbrev Ou:=0x2ebae02e
abbrev Ov:=0x9e7027027
abbrev Ow:=0x8e08de8db6d98177d57946523cd0c1
abbrev Ox:=0xb6db6d000
abbrev Oy:=0xbae02e02e
abbrev Oz:=[(HE,10),(Og,10),(Oi,10),(CM,9)]
abbrev OA:=[(wL,11),(Oj,10),(wY,9),(BE,9),(Ok,9)]
abbrev OB:=[(wL,11),(Br,10),(Ol,10),(Hz,10),(NT,10),(Og,10),(Om,9),(Ou,9),(Ov,9),(Ox,9),(Oy,9),(Kj,9)]
abbrev OC:=0x9ce739ce5294a51
abbrev OD:=0x3c03c03cf
abbrev OE:=[(Hv,10),(OD,10)]
abbrev OF:=0xbaebae02e
abbrev OG:=0x8df8de7597585d244f3ce4493c83873464c5543502481140
abbrev OH:=[(Oe,11),(Mp,11)]
abbrev OI:=[(Hz,10),(HE,10)]
abbrev OJ:=[(OF,11),(Mp,11)]
abbrev OK:=0x6d98d77d58148537923cd0c1
abbrev OL:=0x2aa8002a
abbrev OM:=[(Ou,9),(Bl,8),(wY,8),(Lu,8),(JR,7),(BW,6),(OL,6)]
abbrev ON:=0x529394a51
abbrev OO:=0xbef02f02f
abbrev OP:=[(Oa,11),(OO,11)]
abbrev OQ:=0xd34d00d
abbrev OR:=[(Nj,9),(Kj,9),(OQ,7),(wE,7),(Kv,6),(Hb,6),(zN,6)]
abbrev OT:=0x52949ce31
abbrev OU:=0x38e38e000
abbrev OV:=[(HE,8),(NT,8),(Nj,8),(NU,7),(OU,7),(zN,6),(zP,6)]
abbrev OW:=0x4e7294631
abbrev OX:=0xbaeb8002e
abbrev OY:=0xb2c02c02c
abbrev OZ:=0xa69029029
abbrev Pa:=[(NV,10),(Og,9),(Oi,8),(Om,8),(Ov,8),(OX,8),(Bl,7),(BC,7),(CM,7),(NU,7),(OY,7),(wJ,7),(JR,7),(wY,7),(Lu,7),(OZ,7)]
abbrev Pb:=0xa5294a5294a52739ce51
abbrev Pc:=0x79e79e000
abbrev Pd:=0xdc4f4ba5e
abbrev Pe:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Pf:=[(Du,10),(C4,10),(EZ,10),(Fw,10),(FI,10),(FU,10),(F1,9),(F4,9)]
abbrev Pg:=0xad694a5294
abbrev Ph:=[(Gp,11),(Gy,11),(Ck,10),(Hi,12),(Dc,11),(IN,11),(Jk,11),(JB,11),(KD,11),(FU,10),(KE,10),(F1,9),(AD,9),(y3,9),(zR,9),(C8,9)]
abbrev Pi:=0xad6b5ad2939ce7395273
abbrev Pj:=B 3823
abbrev Pk:=[(Ii,11),(Mp,11),(Ip,10),(Hv,10),(GQ,10),(wU,9),(Mj,9),(Ml,9)]
abbrev Pl:=0xad6b4a5273
abbrev Pm:=[(Gp,11),(MH,11),(DW,11),(MV,10),(Bl,9),(Bu,9),(Na,12),(Nr,11)]
abbrev Pn:=0x9cab5a4e73
abbrev Po:=[(wL,11),(Ck,10),(Hc,10),(Hg,10),(IU,10),(uQ,9),(zZ,9),(Nr,11),(BY,10)]
abbrev Pp:=0x149d6b4a5293
abbrev Pq:=[(EQ,11),(wz,10),(Hi,12),(Na,12),(NP,12),(FU,10),(FD,9),(AD,9),(zR,9),(Lz,9),(C8,9),(Du,9),(DE,9),(Hv,9),(GQ,9),(Pc,9),(IQ,9),(MZ,9),(IZ,9),(DP,9),(vK,9),(LL,9),(KU,9),(Gh,9),(v7,8),(C6,8)]
abbrev Pr:=0x210842108421084210842108421084210
abbrev Ps:=0x2d6ad6b5ad6b5ad6b5ad6b5ad69294a93
lemma Pt:(((((((j2 uL 16769 12358 uN)&&(j2 uQ uS uT uU))&&(j2 uZ vm vn vo))&&(j2 vp vq vr vs))&&((((j2 vD vE vF vG)&&(j2 vM vN vO vQ))&&(j2 vR vS 6212 uN))&&(j2 vV vX vY uU)))&&((((j2 v7 wd 14406 we)&&(j2 wh wj wk uN))&&(j2 wm wo wp we))&&(j2 wr wt 35340 uN)))&&((((j2 wv wx wy we)&&(j2 wz wA wB wC))&&(j2 wE vm wF wG))&&(j2 wL wM wN wO)))=true:=by decide +kernel
lemma Pu:(((((((j2 wW wX 12370 uU)&&(j2 xA xB xC xD))&&(j2 xF vS 39500 uU))&&(j2 xU xV xW we))&&((((j2 x3 yA yB uU)&&(j2 yG yI yJ uU))&&(j2 yL yM yN wC))&&(j2 yR yS yT xD)))&&((((j2 yU yV 10262 uU)&&(j2 y3 y4 y5 wC))&&(j2 zR zS zT xD))&&(j2 Aj Ak Al Am)))&&((((j2 At 83329 12374 we)&&(j2 Au Av 6228 uU))&&(j2 AD AE AF xD))&&(j2 AJ AK AL vQ)))=true:=by decide +kernel
lemma Pv:(((((((j2 AU AV AW uU)&&(j2 AY AZ A6 xD))&&(j2 Bc Bd Be Bf))&&(j2 Br Bs Bt wC))&&((((j2 By Bz BA BB)&&(j2 BJ BK BL uU))&&(j2 BN BO BP xD))&&(j2 BR BS BT vs)))&&((((j2 BY BZ B6 vQ)&&(j2 Ck Cl Cm vG))&&(j2 Cv wx Cw vo))&&(j2 CB CC CD wC)))&&((((j2 CU CV CW vQ)&&(j2 C8 Da 14418 vG))&&(j2 Dc Dd De Bf))&&(j2 Dp Cl Dq vQ)))=true:=by decide +kernel
lemma Pw:(((((((j2 Du DA DB vG)&&(j2 DG DH DI DJ))&&(j2 DW DX DY DZ))&&(j2 C4 EE De xD))&&((((j2 EI EJ EK EL)&&(j2 EN EP Cw wG))&&(j2 EQ ER ES DZ))&&(j2 FD FE FG xD)))&&((((j2 FI FJ FK vQ)&&(j2 FM FN FO xD))&&(j2 FQ FR FT xD))&&(j2 FU FV FW Bf)))&&((((j2 FY vS FZ F0)&&(j2 F2 16769 45646 vs))&&(j2 F4 F5 F6 vG))&&(j2 Ga EJ Gc uU)))=true:=by decide +kernel
lemma Px:(((((((j2 Gh Gi Gj BB)&&(j2 Gm BS Gn Am))&&(j2 Gp Gq Gr Bf))&&(j2 GS GT GU xD))&&((((j2 GW Av 39516 Am)&&(j2 GY AE GZ Bf))&&(j2 Hc Hd He F0))&&(j2 Hi Hj Hk Hl)))&&((((j2 Hs Ht Hu DZ)&&(j2 Hz HA HB vG))&&(j2 HI wd 47694 BB))&&(j2 Ia Ib Ic we)))&&((((j2 Ie If Ig Bf)&&(j2 Ii Ij Ik Bf))&&(j2 Ir Is It wC))&&(j2 IE IF IG vs)))=true:=by decide +kernel
lemma Py:(((((((j2 II AZ IJ IK)&&(j2 IQ IS IT vG))&&(j2 Je Jf Jg IK))&&(j2 JB JC JD Bf))&&((((j2 JK JL JM JN)&&(j2 Ke uS Kf F0))&&(j2 Kj Kk Kl Km))&&(j2 Kp IF Kq vs)))&&((((j2 Kw Kx Ky wO)&&(j2 Ip KH KI xD))&&(j2 KU KV KW xD))&&(j2 K0 K1 K2 Bf)))&&((((j2 K8 K9 La JN)&&(j2 Lz LA LB wC))&&(j2 LF LG LH vQ))&&(j2 LN yM LO DZ)))=true:=by decide +kernel
lemma Pz:(((((((j2 LV LW LX BB)&&(j2 L2 L3 L4 wC))&&(j2 In KH Mf Bf))&&(j2 Mg Mh Mi Hl))&&((((j2 Mj Mk 45658 wC)&&(j2 Mv Mw Mx Bf))&&(j2 ML MM 45642 uU))&&(j2 M2 M3 M4 wC)))&&((((j2 Na Nb Nc DJ)&&(j2 Nj Nk Nl vG))&&(j2 Nm Nn No DZ))&&(j2 Nr Ns Nt Nu)))&&((((j2 Nw CV Nx Ny)&&(j2 NB NC ND Hl))&&(j2 NP NQ NR Nu))&&(j2 NV NW NX IK)))=true:=by decide +kernel
lemma PA:((((j2 Oa Ob Oc Bf)&&(j2 Oe Bs Of DZ))&&(j2 Om On Oo xD))&&((j2 Op Oq Os xD)&&(j2 c9 g4 Pd Pe)))=true:=by decide +kernel
lemma PB:(((((((a7 uL 0 0 6 dk)&&(a7 uQ 528 561 8 uV))&&(a7 uZ 0 0 5 dk))&&(a7 vp 16 18 8 [(uZ,6)]))&&((((a7 uQ 16912 18993 8 vz)&&(a7 vD vI vJ 10 vH))&&(a7 vM 16 16 11 [(vK,11)]))&&(a7 vR 0 0 6 dk)))&&((((a7 vV 16 17 8 [(vT,7)])&&(a7 v7 16 17 8 [(vR,7)]))&&(a7 wh 0 0 5 dk))&&(a7 wm 16 18 8 [(wl,6)])))&&((((a7 wr 0 0 5 dk)&&(a7 wv 16 18 8 [(wu,6)]))&&(a7 wz vI vJ 10 wD))&&(a7 wE 16 18 8 [(uZ,6)])))=true:=by decide +kernel
lemma PC:(((((((a7 wL 16912 19026 11 wP)&&(a7 vV 16 18 8 [(wT,6)]))&&(a7 wW 16 18 8 [(wl,6)]))&&(a7 xA vI vJ 10 xE))&&((((a7 xF 16 17 8 [(vR,7)])&&(a7 uQ 16 18 8 [(uZ,6)]))&&(a7 vD vI vJ 10 xM))&&(a7 wW 16 17 8 [(xN,7)])))&&((((a7 xU 528 561 8 xX)&&(a7 x3 16 17 8 [(uO,7)]))&&(a7 xF 16 16 7 [(vR,7)]))&&(a7 yG 16 17 7 [(yF,6)])))&&((((a7 yL yP yQ 10 yO)&&(a7 yR 16 16 9 [(uQ,9)]))&&(a7 x3 16 16 7 [(uO,7)]))&&(a7 xU 16 16 7 [(uO,7)])))=true:=by decide +kernel
lemma PD:(((((((a7 yU 16 16 7 [(vT,7)])&&(a7 wW 16 16 7 [(xN,7)]))&&(a7 y3 yP zB 9 zA))&&(a7 xU 16 17 8 [(xT,7)]))&&((((a7 xU 16 16 7 [(xT,7)])&&(a7 uL 0 0 5 dk))&&(a7 zR 16 16 9 [(vp,9)]))&&(a7 zR 16 16 9 [(zH,9)])))&&((((a7 zR zV zW 9 zU)&&(a7 v7 16 17 8 [(uL,7)]))&&(a7 Aj 16912 17968 9 An))&&(a7 uQ 16 17 8 [(uL,7)])))&&((((a7 xU 16912 19025 8 As)&&(a7 At 16 16 7 [(uL,7)]))&&(a7 Au 16 16 7 [(vR,7)]))&&(a7 vR 0 0 5 dk)))=true:=by decide +kernel
lemma PE:(((((((a7 v7 vI vJ 7 AB)&&(a7 AD AH AI 9 AG))&&(a7 AJ 16 17 11 [(yR,10)]))&&(a7 AJ yP yQ 11 AM))&&((((a7 AJ vI AO 11 AN)&&(a7 AJ vI AQ 11 AP))&&(a7 AJ zV AS 11 AR))&&(a7 AU 16 16 7 [(Az,7)])))&&((((a7 AY vI Ba 9 A7)&&(a7 Bc 16 16 10 [(AY,10)]))&&(a7 uQ 16 18 8 [(uL,6)]))&&(a7 uQ 16 17 7 [(uL,6)])))&&((((a7 AY 16 16 9 [(v7,9)])&&(a7 AY 16 16 9 [(uQ,9)]))&&(a7 AY 16912 19025 9 Bk))&&(a7 Br 16 16 9 [(Bl,9)])))=true:=by decide +kernel
lemma PF:(((((((a7 wW 16 17 7 [(wl,6)])&&(a7 By 16 16 8 [(wY,8)]))&&(a7 Br 16912 17968 9 BG))&&(a7 BJ 16 17 7 [(BH,6)]))&&((((a7 y3 16 16 8 [(BM,8)])&&(a7 BN 16 16 8 [(Bu,8)]))&&(a7 BR 16 16 6 [(BQ,6)]))&&(a7 BY 16 17 10 [(Bl,9)])))&&((((a7 BY 16 16 10 [(Bn,10)])&&(a7 BY 16 16 10 [(Br,10)]))&&(a7 BY 16 17 10 [(Bu,9)]))&&(a7 BY 16912 19025 10 B9)))&&((((a7 BY Cb Cc 10 Ca)&&(a7 Au 16 17 8 [(vR,7)]))&&(a7 Au 16 18 8 [(vR,6)]))&&(a7 Au 16 16 6 [(vR,6)])))=true:=by decide +kernel
lemma PG:(((((((a7 Ck 16 16 9 [(Au,9)])&&(a7 Ck 16 16 9 [(Aw,9)]))&&(a7 Ck 528 593 9 Cn))&&(a7 Ck Cb Cp 9 Co))&&((((a7 vV 528 561 8 Cr)&&(a7 xA 16912 17968 9 Cu))&&(a7 Cv 0 0 5 dk))&&(a7 vV 16912 18993 8 Cx)))&&((((a7 xA 16 16 9 [(wU,9)])&&(a7 CB 16912 17968 9 CE))&&(a7 wW 16 16 6 [(xN,6)]))&&(a7 xA zV CK 9 CJ)))&&((((a7 AY AH CS 9 CR)&&(a7 CU 16 17 11 [(Br,10)]))&&(a7 CU 16 17 11 [(xA,10)]))&&(a7 CU vI C0 11 CZ)))=true:=by decide +kernel
lemma PH:(((((((a7 CU vI AQ 11 C1)&&(a7 CU zV C3 11 C2))&&(a7 C8 vI Ba 8 Db))&&(a7 Dc vI Dh 10 Df))&&((((a7 BR 16 17 8 [(BQ,7)])&&(a7 Ck 16 16 9 [(BU,9)]))&&(a7 Ck Cb Dl 9 Dk))&&(a7 xF 16 16 6 [(vR,6)])))&&((((a7 Dp yP Ds 10 Dr)&&(a7 Du yP DD 8 DC))&&(a7 DG 16 16 12 [(AJ,12)]))&&(a7 DG 16 17 12 [(Bc,11)])))&&((((a7 DG yP DL 12 DK)&&(a7 DG 16 16 12 [(CU,12)]))&&(a7 DG DN DO 12 DM))&&(a7 DW 16912 19026 11 EA)))=true:=by decide +kernel
lemma PI:(((((((a7 C4 vI EG 10 EF)&&(a7 EI 0 0 5 dk))&&(a7 EN 16 17 7 [(EM,6)]))&&(a7 EQ vI EU 11 ET))&&((((a7 Du 528 592 9 EW)&&(a7 zR 16912 17968 9 EY))&&(a7 At 16 17 8 [(uL,7)]))&&(a7 At 16 18 8 [(uL,6)])))&&((((a7 AD 16 16 9 [(At,9)])&&(a7 AD 16 16 9 [(zX,9)]))&&(a7 AD 16 16 9 [(zH,9)]))&&(a7 AD AH E9 9 E8)))&&((((a7 xU 16 16 6 [(xT,6)])&&(a7 AD vI Ba 8 Fy))&&(a7 AU 16 16 6 [(Az,6)]))&&(a7 FD 16912 17968 8 FH)))=true:=by decide +kernel
lemma PJ:(((((((a7 FI 528 528 9 FL)&&(a7 FM 16 16 7 [(Ap,7)]))&&(a7 FQ 16 16 7 [(FP,7)]))&&(a7 FU 16912 17968 9 FX))&&((((a7 FY 16 16 8 [(xF,8)])&&(a7 F2 16 16 7 [(uL,7)]))&&(a7 F4 16 16 8 [(F3,8)]))&&(a7 Du 16 16 9 [(vV,9)])))&&((((a7 Ga 16 18 8 [(EI,6)])&&(a7 y3 16 17 8 [(yY,7)]))&&(a7 Gh 16912 17968 8 Gk))&&(a7 Gm 528 528 7 Go)))&&((((a7 Gp 16 16 10 [(DE,10)])&&(a7 Gp 16 17 10 [(Ga,9)]))&&(a7 Gp 16 16 10 [(Du,10)]))&&(a7 Gp 16 17 10 [(EB,9)])))=true:=by decide +kernel
lemma PK:(((((((a7 Gp Cb Gu 10 Gs)&&(a7 zR 16 16 9 [(BC,9)]))&&(a7 wm 16 18 8 [(zL,6)]))&&(a7 uQ 16 16 6 [(uL,6)]))&&((((a7 zR vI vJ 8 Gv)&&(a7 BY 16 16 10 [(zR,10)]))&&(a7 BY 16 17 10 [(wm,9)]))&&(a7 BY zV Gx 10 Gw)))&&((((a7 FI 16 16 10 [(AD,10)])&&(a7 At 528 561 8 GA))&&(a7 F2 16 17 8 [(uL,7)]))&&(a7 FD 16 16 9 [(F2,9)])))&&((((a7 FD 16 16 9 [(zX,9)])&&(a7 FD Cb GK 9 GJ))&&(a7 wm 16 17 7 [(wl,6)]))&&(a7 zR 16 16 9 [(wm,9)])))=true:=by decide +kernel
lemma PL:(((((((a7 zR zV zW 9 GP)&&(a7 GS 16 16 8 [(yW,8)]))&&(a7 F4 16 16 8 [(yY,8)]))&&(a7 GW 16 16 8 [(xF,8)]))&&((((a7 GY vI Ba 10 G0)&&(a7 Hc 16 16 9 [(F2,9)]))&&(a7 Hc 16 16 9 [(G1,9)]))&&(a7 Hc 16912 20082 9 Hf)))&&((((a7 Hi 16 17 12 [(FI,11)])&&(a7 Hi yP Hn 12 Hm))&&(a7 Hi vI Hp 12 Ho))&&(a7 Hi DN Hr 12 Hq)))&&((((a7 Hs 16 16 10 [(Hc,10)])&&(a7 Hs 16 16 10 [(Hv,10)]))&&(a7 Hs 528 528 10 Hx))&&(a7 Hz vI HD 9 HC)))=true:=by decide +kernel
lemma PM:(((((((a7 Hs 16 16 10 [(HE,10)])&&(a7 HI 16 16 8 [(v7,8)]))&&(a7 Hz 16 16 7 [(BC,7)]))&&(a7 F2 16 16 6 [(uL,6)]))&&((((a7 wE 16 16 6 [(uZ,6)])&&(a7 Hs Cb HR 10 HQ))&&(a7 Hz 16 16 9 [(BC,9)]))&&(a7 Hs 528 528 10 HS)))&&((((a7 Hs HY HZ 10 HX)&&(a7 Hi 16 16 11 [(Hs,11)]))&&(a7 Ia 16 16 7 [(CG,7)]))&&(a7 FD yP zB 9 Id)))&&((((a7 FI 16 16 10 [(FD,10)])&&(a7 Ie 16 16 10 [(Hv,10)]))&&(a7 Hi 528 528 11 Ih))&&(a7 Ii 16 16 10 [(Hg,10)])))=true:=by decide +kernel
lemma PN:(((((((a7 Hi 528 528 11 Il)&&(a7 Hi 528 561 11 Im))&&(a7 GY 16 16 10 [(AD,10)]))&&(a7 Hi 528 528 11 Io))&&((((a7 Hc 16 17 7 [(uL,6)])&&(a7 Ir 16 16 7 [(FB,7)]))&&(a7 Hi Iz IA 11 Iy))&&(a7 Dc 16912 17968 10 IB)))&&((((a7 IE 16 16 6 [(ID,6)])&&(a7 II yP IM 10 IL))&&(a7 IQ 16 16 9 [(wJ,9)]))&&(a7 IQ vI EG 8 IX)))&&((((a7 Je 16 16 10 [(IP,10)])&&(a7 Je 16 16 10 [(vD,10)]))&&(a7 Je 16 16 10 [(IU,10)]))&&(a7 Je 16 17 10 [(CO,9)])))=true:=by decide +kernel
lemma PO:(((((((a7 Je Cb Jj 10 Ji)&&(a7 wz Cb Jq 9 Jp))&&(a7 wv 16 16 6 [(Cv,6)]))&&(a7 wz 16 16 9 [(HK,9)]))&&((((a7 wz 16 16 9 [(vZ,9)])&&(a7 wz yP Js 9 Jr))&&(a7 wz 528 560 9 Jv))&&(a7 wz 16 16 9 [(vA,9)])))&&((((a7 wz DN JA 9 Jz)&&(a7 JB 16 16 10 [(wz,10)]))&&(a7 AD 16 16 9 [(Aw,9)]))&&(a7 AD yP JF 9 JE)))&&((((a7 JB 16 16 10 [(Ip,10)])&&(a7 yU 528 561 8 JG))&&(a7 vV 16 17 7 [(vT,6)]))&&(a7 JK 16 16 8 [(wU,8)])))=true:=by decide +kernel
lemma PP:(((((((a7 BN 528 560 9 JT)&&(a7 JB 16 17 11 [(Ip,10)]))&&(a7 JB 16 17 11 [(Fw,10)]))&&(a7 JB yP DD 11 J1))&&((((a7 JB yP DD 11 J2)&&(a7 JB DN J4 11 J3))&&(a7 JB 528 528 10 J6))&&(a7 BR 16 16 7 [(BQ,7)])))&&((((a7 AD 16 16 9 [(wW,9)])&&(a7 AD Cb Jj 9 J9))&&(a7 JB 528 528 10 Ka))&&(a7 BN 16 16 9 [(Bu,9)])))&&((((a7 JB 528 528 10 Kb)&&(a7 JB vI Kd 10 Kc))&&(a7 Ke 16 16 9 [(uQ,9)]))&&(a7 F2 16 18 8 [(uL,6)])))=true:=by decide +kernel
lemma PQ:(((((((a7 Kj 16 17 8 [(Kh,7)])&&(a7 Kp 16 16 6 [(Ko,6)]))&&(a7 Kw 16 16 10 [(Ke,10)]))&&(a7 Kw 16 17 10 [(F2,9)]))&&((((a7 Kw 16 16 10 [(Kg,10)])&&(a7 Kw 16 16 10 [(Hc,10)]))&&(a7 Kw 16 17 10 [(uQ,9)]))&&(a7 Kw KB KC 10 KA)))&&((((a7 Ip vI vJ 10 KJ)&&(a7 wz vI KN 10 KM))&&(a7 KU vI EG 10 KX))&&(a7 K0 16 16 11 [(KY,11)])))&&((((a7 KU yP zB 10 K7)&&(a7 K8 16 16 9 [(Bl,9)]))&&(a7 vp 16 16 6 [(uZ,6)]))&&(a7 Je 16 17 11 [(vD,10)])))=true:=by decide +kernel
lemma PS:(((((((a7 Je 16 17 11 [(IZ,10)])&&(a7 Je yP Lk 11 Lj))&&(a7 Je yP DD 11 Ll))&&(a7 Je DN Ln 11 Lm))&&((((a7 Lz AH AI 9 LC)&&(a7 LF DN LJ 11 LI))&&(a7 CU 16 16 11 [(AY,11)]))&&(a7 LN 16 16 11 [(yL,11)])))&&((((a7 xA yP zB 10 LS)&&(a7 C4 vI KN 10 LU))&&(a7 LV 16 16 9 [(Bl,9)]))&&(a7 Aj 16 16 9 [(zZ,9)])))&&((((a7 xU 16 17 8 [(uO,7)])&&(a7 FM 16 16 9 [(Ap,9)]))&&(a7 FM zV L0 9 LZ))&&(a7 L2 16 16 8 [(L1,8)])))=true:=by decide +kernel
lemma PT:(((((((a7 DG vI L6 12 L5)&&(a7 DG zV Ma 12 L9))&&(a7 In 16 16 11 [(Ip,11)]))&&(a7 Mg 16 16 12 [(AJ,12)]))&&((((a7 Mj 16 16 8 [(wW,8)])&&(a7 Ii yP DD 10 Mo))&&(a7 Gp DN Mt 10 Ms))&&(a7 Mv 16 16 10 [(LD,10)])))&&((((a7 Mv 16 16 10 [(wz,10)])&&(a7 CB 16 16 9 [(wU,9)]))&&(a7 Mv 16 16 10 [(vD,10)]))&&(a7 vV 16 16 6 [(vT,6)])))&&((((a7 Mv Cb MC 10 MB)&&(a7 Mv 528 528 10 MD))&&(a7 Mv 528 528 10 ME))&&(a7 Mv 528 528 10 MF)))=true:=by decide +kernel
lemma PU:(((((((a7 Mv vI Kd 10 MG)&&(a7 ML 16 18 8 [(MK,6)]))&&(a7 wm 16 16 6 [(zL,6)]))&&(a7 DW 16 17 10 [(MI,9)]))&&((((a7 DW 16 17 10 [(MN,9)])&&(a7 DW 16 17 10 [(MO,9)]))&&(a7 DW 16 17 10 [(wm,9)]))&&(a7 DW 16 17 10 [(MQ,9)])))&&((((a7 DW vI MU 10 MT)&&(a7 BN 16 16 7 [(Bu,7)]))&&(a7 BY 528 560 9 MW))&&(a7 Ck zV MY 8 MX)))&&((((a7 Lz zV M1 8 M0)&&(a7 M2 528 528 7 M5))&&(a7 Na Nf Ng 11 Nd))&&(a7 wr 0 0 4 dk)))=true:=by decide +kernel
lemma PV:(((((((a7 yG 16 16 5 [(Nh,5)])&&(a7 Nj 16 17 7 [(Ni,6)]))&&(a7 Nm 16912 18992 9 Np))&&(a7 y3 16 16 7 [(xU,7)]))&&((((a7 Nr vI HD 10 Nv)&&(a7 Nw 16 16 12 [(CU,12)]))&&(a7 NB NF NH 12 NE))&&(a7 EQ 16 16 10 [(AD,10)])))&&((((a7 xA 16 16 9 [(v7,9)])&&(a7 xA 16 16 9 [(zX,9)]))&&(a7 xA yP NJ 9 NI))&&(a7 EQ 528 528 10 NK)))&&((((a7 EQ 16 16 10 [(xA,10)])&&(a7 EQ 528 528 10 NL))&&(a7 EQ 528 528 10 NM))&&(a7 EQ 16 16 10 [(Ck,10)])))=true:=by decide +kernel
lemma PW:(((((((a7 EQ zV NO 10 NN)&&(a7 NP 16 16 11 [(wL,11)]))&&(a7 Hz 528 561 8 NS))&&(a7 Nj 16 17 8 [(MQ,7)]))&&((((a7 NV 16 17 10 [(wE,9)])&&(a7 NV 16 16 10 [(Hz,10)]))&&(a7 NV 16 17 10 [(MQ,9)]))&&(a7 NV zV NZ 10 NY)))&&((((a7 NP 16 16 11 [(NV,11)])&&(a7 Oa 528 528 10 Od))&&(a7 Oe 16 16 10 [(Br,10)]))&&(a7 Om 16 16 8 [(Lu,8)])))&&((((a7 Op 528 528 8 Ot)&&(a7 NP 16 17 12 [(Oa,11)]))&&(a7 NP 16 17 12 [(Oe,11)]))&&(a7 NP vI Hp 12 Oz)))=true:=by decide +kernel
lemma PX:(((((((a7 NP yP Js 12 OA)&&(a7 NP Nf OC 12 OB))&&(a7 Nm 528 528 10 OE))&&(a7 NP 16 16 11 [(OF,11)]))&&((((a7 NP 528 528 11 OH)&&(a7 NV 528 528 10 OI))&&(a7 Nm 16 16 10 [(Hv,10)]))&&(a7 NP 528 528 11 OJ)))&&((((a7 Op 16 17 8 [(xU,7)])&&(a7 Oa Cb ON 10 OM))&&(a7 NP 528 528 11 OP))&&(a7 NV 16 17 10 [(BC,9)])))&&((((a7 NV 16 17 10 [(Kh,9)])&&(a7 NV Cb OT 10 OR))&&(a7 NV Cb OW 9 OV))&&(a7 Om 16 16 7 [(Lu,7)])))=true:=by decide +kernel
lemma PY:((((a7 NP KB Pb 11 Pa)&&((a7 c9 zV Pg 14 Pf)&&(a7 c9 KB Pi 14 Ph)))&&((a7 c9 zV Pl 14 Pk)&&(a7 c9 zV Pn 14 Pm)))&&((a7 c9 DN Pp 14 Po)&&(a7 c9 Pr Ps 14 Pq)))=true:=by decide +kernel
lemma PZ:(((((((X (Y 0x51350e4cd48c207081) uO uL uM uM)&&(a6 uR uM))&&(X (Y uY) uW uQ uX uR))&&(X (Y 0x8e18df8d68548137d240d38c34b3094083874c51444835825010c0) vt vp uX uR))&&((((X (Y 0x512302341380) uZ uZ vu uM)&&(a6 vv vu))&&(X (Y vx) vw vp uX vv))&&(X (Y 0x387182301) uL uL vy uM)))&&((((X (Y 0x51350e4cd48c388207306302181) uO uL vy uM)&&(X (Y 0x4ce482301) uZ uZ vy uM))&&(X (Y vC) vA uQ vB vy))&&(a6 uX vB)))&&((((X (Y vL) vK vD uX uX)&&(X (Y 0x44e34c30b3882071c6185302181040) vT vR vU uM))&&(a6 vW vU))&&(X (Y v5) vZ vV v4 vW)))=true:=by decide +kernel
lemma Qa:(((((((X (Y 0x30b385200) vR vR v6 uM)&&(a6 wc v6))&&(X (Y wg) wf v7 v4 wc))&&(X (Y 0x71a69961469369261048d68c688507206684501200) wl wh vy wi))&&((((a6 wn vy)&&(X (Y 0x85d8dc71b8587d67536d24d145048f58d3cc48b5894c72c42411c0) wq wm v4 wn))&&(X (Y 0x8e081f7d18cf44e38d38b8093882077c53431c2) wu wr wi v6))&&(a6 ww wi)))&&((((X (Y 0x8e081f65174e68d34b448387) wv wv v4 ww)&&(X (Y 0x7de8d78d48534d148f84e50d54c7c37825c1440) wH wE uX uR))&&(X (Y 0x8e18e07d75d58548138d284f80e7cd5cc4c5483542501140) wI wE uX uR))&&(X (Y wK) wJ uQ vB vy)))&&((((X (Y 0x8a08d78167d559485379240e3cd1020c1) wQ wL wR uX)&&(X (Y wS) v7 v7 vW wc))&&(X (Y 0x7597585114ce48d4c85074864c5502481) wT wh vu wi))&&(a6 wc vu)))=true:=by decide +kernel
lemma Qb:(((((((X (Y wV) wU vV vW wc)&&(X (Y wZ) wY wW vW wn))&&(a6 xG v6))&&(X (Y 0x44e34c1c62052432c2181040) xH xF xI xG))&&((((X (Y 0x8e08118cf44e80d80c30b7c93882073461851c3302181040) xJ xF xI xG)&&(X (Y 0x5124ce50d34c502081380) uZ uZ xK uM))&&(a6 xL xK))&&(X (Y uY) uW uQ xI xL)))&&((((X (Y 0x8e18df8d68547d359259159058f48e50d48c30b4895073851c45031420810c0) vw vp xI vv)&&(X (Y xO) xN uL uM uM))&&(a6 xP uM))&&(X (Y xS) xQ wW xR xP)))&&((((X (Y 0x69969164e60c38b387305182301) xT vR vy uM)&&(a6 xP vy))&&(X (Y xZ) xY xU xR xP))&&(X (Y 0x5d22c6140) yC x3 xR xP)))=true:=by decide +kernel
lemma Qc:(((((((X (Y yE) yD xF xR xP)&&(X (Y 0x6d8552246) yF wh wi wi))&&(a6 yH wi))&&(X (Y 0x75c75b7167156d35c9588207205504103681) yK yG xR yH))&&((((X (Y 0x71a71871169064e60d2072c6081140) yW yU vy vU)&&(X (Y 0x40e288387184102301) xN uL vy uM))&&(X (Y 0x7195935904cd48c287101) yX wW vy vy))&&(X (Y yZ) yY xF vy uM)))&&((((a6 zC xK)&&(X (Y 0x48d501380) uZ uZ v6 uM))&&(a6 zD v6))&&(X (Y zF) vp vp zE zD)))&&((((X (Y zG) xT vR wi uM)&&(X (Y zI) zH xU xP yH))&&(X (Y zI) zH xU vy wi))&&(X (Y zK) zJ xF vy uM)))=true:=by decide +kernel
lemma Qd:(((((((X (Y 0x5944d040e484102301) zL uZ vy uM)&&(X (Y 0x6995134d269164f60e50b4c94882c52032422c1200) zM wr vy v6))&&(X (Y zO) zN uL a3 a3))&&(X (Y zQ) zP uL a3 a3))&&((((a8 vy cZ zC)&&(a8 vy dg zD))&&(a8 vy di zE))&&(a8 vy b9 xP)))&&((((X (Y zY) zX v7 xP xP)&&(X (Y Ai) zZ uQ vy vy))&&(X (Y zK) zJ xF vv xG))&&(a6 Ao vy)))&&((((X (Y zI) zH xU vv Ao)&&(a6 vv vy))&&(X (Y Aq) Ap xU wn yH))&&(X (Y 0x512608647686) wh wh Ar wi)))=true:=by decide +kernel
lemma Qe:(((((((a6 wn Ar)&&(X (Y Ax) Aw Au vy uM))&&(X (Y Ay) vT vR a3 a3))&&(X (Y AA) Az uL a3 a3))&&((((X (Y AC) zX v7 a3 a3)&&(a6 zC vy))&&(a6 zD vy))&&(a6 zE vy)))&&((((a8 vy cU vv)&&(a8 vy cW wn))&&(X (Y 0x5125cf30b509385483200) AT xF uM v6))&&(X (Y 0x44e34c30b2c8387306205142081380) Az uL xK uM)))&&((((X (Y 0x5d251144d34c5cb4484c72c64c53421c0) AX AU uM xK)&&(X (Y Bb) AY AY xK uM))&&(a6 Bg uM))&&(a6 Bh uM)))=true:=by decide +kernel
lemma Qf:(((((((X (Y wS) v7 v7 Bi Bh)&&(X (Y 0x4ce50d48c207081) uQ uQ Bj Bi))&&(X (Y AA) Az uL wi uM))&&(X (Y Ay) vT vR wi uM))&&((((a8 wi b9 Bg)&&(a8 wi cU Bi))&&(a8 wi cV Bj))&&(a8 wi cY Ao)))&&((((X (Y Bb) AY AY vU wi)&&(X (Y 0x5124ce50d34c5c8447206205502081380) Bl uQ Bm Bi))&&(X (Y Bo) Bn y3 xK vy))&&(X (Y Bq) Bl uQ Bp vy)))&&((((X (Y 0x6976514ce605482301) Br Br v6 Bp)&&(X (Y Bw) Bu uQ Bv Bi))&&(X (Y Bx) wl wh Ar xK))&&(X (Y wZ) wY wW vU Ar)))=true:=by decide +kernel
lemma Qg:(((((((X (Y Bw) Bu uQ vU wi)&&(X (Y BD) BC uQ vu uM))&&(X (Y BF) BE xU vu vy))&&(X (Y wZ) wY wW vu vy))&&((((X (Y 0x71a69969659461351261048d48c408347306) BH wh Ar xK)&&(X (Y 0x7196986166146134d269050d4cc64a4c8647346) BM BJ xK Ar))&&(X (Y Bo) Bn y3 vU xK))&&(X (Y Bq) Bl uQ vU wi)))&&((((X (Y 0x6565937114d040e40d68c64b5885064c5402340) BQ vR a3 a3)&&(X (Y BV) BU BR a3 a3))&&(X (Y 0x75a5d461368d50c448347306) BW wh vU wi))&&(X (Y 0x75a7186975d4613592507686205504681) BX wh vU wi)))&&((((a8 vU cY Bm)&&(a8 vU cZ B7))&&(a6 B7 xK))&&(a8 vU dg B8)))=true:=by decide +kernel
lemma Qh:(((((((a6 B8 v6)&&(a8 vU di Bv))&&(a8 vU b9 xR))&&(a6 xR vU))&&((((a8 vU cU vW)&&(a6 vW vu))&&(X (Y Ax) Aw Au Cd Bm))&&(X (Y xO) Ce vR uM uM)))&&((((X (Y 0x75c69875171068e60c2852c4182200) Cf Au a3 a3)&&(X (Y 0x69871168e60c2ca2c52c4182200) Cg vR a3 a3))&&(X (Y Ci) Ch vR a3 a3))&&(X (Y 0x75c75170e68c2ca2c82862052c4182100) Cj vR a3 a3)))&&((((a8 uM cP Bg)&&(a8 uM cU Bh))&&(a8 uM cW Cd))&&(a8 uM cY xP)))=true:=by decide +kernel
lemma Qi:(((((((X (Y 0x75975168e64c38b3871c6305182301040) Cq vR vU uM)&&(X (Y 0x75a75975168e64c2c82071c62051822c1040) Cq vR wi uM))&&(X (Y Ct) Cs Au wi uM))&&(X (Y wV) wU vV Ar vU))&&((((X (Y Cz) Cy vV vu wi)&&(X (Y 0x5124d15cf4ce48c30b5094483873c64c54833421c0) CA xF vu uM))&&(X (Y zO) zN uL vu uM))&&(X (Y xO) xN uL a3 a3)))&&((((X (Y 0x75c65845034c2ca2851441811c0) CF wW a3 a3)&&(X (Y CH) CG vR a3 a3))&&(X (Y 0x745682600) CI vR a3 a3))&&(X (Y CL) xA xA xK vu)))&&((((X (Y CN) CM xU xL Ao)&&(X (Y AC) zX v7 wc xP))&&(X (Y BF) BE xU wc xP))&&(X (Y 0x5d45cc4485061c53424c0) CO v7 wc wc)))=true:=by decide +kernel
lemma Qj:(((((((X (Y 0x5d44d14ce5cc30b4483875064c53421c0) CP vR vu uM)&&(X (Y 0x5125115cf50e50c50b4893084451432c2140) CQ wr vu v6))&&(X (Y zQ) zP uL vu uM))&&(X (Y 0x75a6975d46535114ce4cd74c68b6485c65054c2340) CT vR vu uM))&&((((a8 vu b9 Bh)&&(a6 Bh vu))&&(a8 vu cP Bi))&&(a6 Bi wi)))&&((((a8 vu cV CX)&&(a6 CX Bp))&&(a8 vu cW CY))&&(a6 CY Ar)))&&((((a8 vu cZ xL)&&(a6 xL vu))&&(a8 vu dg wc))&&(X (Y C5) C4 AY vU wi)))=true:=by decide +kernel
lemma Qk:(((((((X (Y xO) C6 v7 a3 a3)&&(X (Y 0x75c75a65871669459371165050e40d68c58b4ca348387506405344380) C7 BR a3 a3))&&(X (Y xS) xQ wW vU vy))&&(X (Y 0x71140e68b40a288306605304182) Aw Au CY B8))&&((((X (Y 0x69969659371159058e40d68c64b5885064c5402340) BQ vR xK uM)&&(X (Y BV) BU BR vv xL))&&(X (Y Ci) Ch vR vu uM))&&(X (Y 0x75959451158d34b40a3885074c5584502) Di BR a3 a3)))&&((((X (Y 0x75961671459371140e68d58c68b38a388507506) Dj BR a3 a3)&&(X (Y xO) Ce vR a3 a3))&&(a8 vu cY vv))&&(X (Y Ax) Ck Ck Dm vu)))&&((((X (Y Do) Dn xF Dm uM)&&(X (Y yZ) yY xF a3 a3))&&(X (Y zK) zJ xF a3 a3))&&(X (Y yE) yD xF a3 a3)))=true:=by decide +kernel
lemma Ql:(((((((X (Y 0x5d651271175060e68c2852c4182200) Dp Dp vU Dm)&&(X (Y xZ) yL y3 vU vy))&&(X (Y 0x75a69965669465171058e68d34b40a5083874c5584501) Dt BR a3 a3))&&(X (Y DF) DE Du a3 a3))&&((((a6 Bm vy)&&(a6 B8 vU))&&(a6 Bv vU))&&(a6 xR uM)))&&((((X (Y DR) DP vD DQ uX)&&(X (Y DT) wm wm DS wn))&&(X (Y 0x8a189e89c71b8996588567936d24d048f3cd58c4845830c14c0) DU wm DS wn))&&(X (Y 0x8a185f89c71b8988565958526d06cf54d7cc6c45413c0) DV wm DS wn)))&&((((X (Y 0x4d15d05ce44d58c44a4c84061c5344282100) EB v7 EC vv)&&(X (Y 0x5944d040e50d48c288207102081) zZ uQ EC xL))&&(X (Y Bw) Bu uQ Bp vy))&&(a6 ED uM)))=true:=by decide +kernel
lemma Qm:(((((((X (Y Do) Dn xF EC ED)&&(a6 EC Bp))&&(X (Y xO) C6 v7 EH wc))&&(X (Y zI) zH xU EH wn))&&((((X (Y 0x75a69965171044e68d34b40a2c8387) EM EI wi vu)&&(a6 EO wi))&&(X (Y 0x75934b40a388447) EN EN EH EO))&&(a6 EH Dm)))&&((((X (Y 0x45040e34c2881c62052c4102181040) EV vR wi uM)&&(X (Y C5) C4 AY Dm vu))&&(X (Y zI) zH xU vu vy))&&(X (Y 0x71a69971869671351261048e40d48c708587406382341300) EX xU vu vy)))&&((((X (Y E7) EZ zR wi vu)&&(X (Y AC) zX v7 CY zD))&&(X (Y Fx) Fw AD wi vu))&&(X (Y zG) xT vR a3 a3)))=true:=by decide +kernel
lemma Qn:(((((((X (Y zI) zH xU a3 a3)&&(X (Y Ax) Aw Au a3 a3))&&(X (Y FA) Fz AU a3 a3))&&(X (Y FC) FB xF a3 a3))&&((((X (Y Aq) Ap xU a3 a3)&&(X (Y 0x4d25915cf58e44d34c30b44a4c94883873c64053432821c0) FP xF a3 a3))&&(X (Y 0x5945cf40e30b489288385503102200) F1 FY Dm uM))&&(X (Y 0x6da6d56145526cf68e60d54c3095085073434824811c0) F3 F2 wi vy)))&&((((X (Y DR) DP vD F7 xI)&&(X (Y DF) DE Du xK vU))&&(X (Y 0x64e708407) EI EI xK vu))&&(a6 Gb xK)))&&((((X (Y 0x71064e68d207081) Ga Ga Gd Gb)&&(X (Y Gf) EB v7 F7 vv))&&(X (Y xZ) yL y3 Dm Dm))&&(X (Y Bo) Bn y3 Dm Dm)))=true:=by decide +kernel
lemma Qo:(((((((X (Y Gf) EB v7 a3 a3)&&(X (Y 0x75c7597585d65914d044d5cc58a4c7446405344301140) Gg wW a3 a3))&&(X (Y 0x6996566946937114d068f4ce50d64c58b5094c84063453c41032420c1040) Gl xF a3 a3))&&(a8 Dm cZ Gb))&&((((a8 Dm dg Gd)&&(a8 Dm dj Bv))&&(a8 Dm b9 F7))&&(X (Y BD) BC uQ v6 vy)))&&((((X (Y 0x5945124d040e50d34c504102081380) zL uZ xK uM)&&(a6 uR xK))&&(X (Y 0x7194d058d48c101) wm wm F7 uR))&&(X (Y BD) BC uQ a3 a3)))&&((((X (Y 0x59440e48d102501380) zL uZ Dm uM)&&(X (Y Bx) wl wh Dm wi))&&(X (Y 0x71a59461368d50c408347306) BH wh Dm wi))&&(a8 Dm cY zE)))=true:=by decide +kernel
lemma Qp:(((((((a6 Gd v6)&&(a8 Dm cU EH))&&(a6 EH vu))&&(X (Y Gz) Gy BY Dm Dm))&&((((X (Y E7) EZ zR vy vy)&&(X (Y GE) GB xU xP yH))&&(a6 GF vy))&&(X (Y 0x6da6d86ce68d60c3493882473063433020c1380) GG uL a3 a3)))&&((((X (Y GI) GH uL a3 a3)&&(a8 vy dh GF))&&(X (Y 0x698512688647606302341380) BC uQ Cd Bi))&&(a6 Cd Ar)))&&((((X (Y DT) wm wm CY Cd)&&(X (Y BD) BC uQ GM Bi))&&(X (Y BD) BC uQ Ar wi))&&(X (Y 0x71a71869671459271145068f48e60c60b589508485403302) GN wr Ar v6)))=true:=by decide +kernel
lemma Qq:(((((((X (Y 0x71a71145068f3ce64d64b4093483c53c42430c2241) GO wr Ar v6)&&(a8 Ar b9 Cd))&&(a8 Ar cU CY))&&(a8 Ar cV GM))&&((((a8 Ar cY wn)&&(X (Y GR) GQ zR Ar Ar))&&(X (Y 0x8a089e89b6d98167d579465238d40a3893483060c1) GV F4 vy vy))&&(X (Y 0x8a089c79a69889180f78b38a709685304603182) GX GW vy uM)))&&((((X (Y GR) GQ zR vy vy)&&(X (Y 0x81f80f7c9387783182301) G1 F2 G2 GF))&&(X (Y 0x85f8547d379238d3493873060c2081) Ha uZ uM uM))&&(X (Y 0x8608548137923cd0c1) Hb uZ uM uM)))&&((((a8 uM cX G2)&&(X (Y 0x7cf809387783182301) Hc Hc vy uM))&&(X (Y 0x8a07cf40e809288387184783102301) Hg Hc vy uM))&&(X (Y 0x85e6d83cc2468438027c1780) Hh FD a3 a3)))=true:=by decide +kernel
lemma Qr:(((((((X (Y Hw) Hv zR wi vu)&&(X (Y Hw) Hv zR vy vy))&&(X (Y 0x6da6956945536cf4ce50d6cc6896485475063c30c22414c0) Hy F2 vu vy))&&(X (Y GI) GH uL vu uM))&&((((X (Y HF) HE Hz vu vu)&&(X (Y HG) Hv zR v6 v6))&&(X (Y HG) Hv zR HH vy))&&(X (Y HG) Hv zR a3 a3)))&&((((X (Y 0x81e79a8196588117cf78b689387645603182301) HJ HI xK vu)&&(X (Y HL) HK v7 a3 a3))&&(X (Y 0x85f85e6d96588558147d37923cd34c4835025414c0) HE Hz a3 a3))&&(X (Y 0x85e3cc2468438027c1780) HM F2 xK xK)))&&((((X (Y 0x85f7de8557d479354f50d3cc489387306503182081380) HN wE xK uM)&&(a8 xK cY zC))&&(a8 xK dg HO))&&(a6 HO v6)))=true:=by decide +kernel
lemma Qs:(((((((a8 xK dh HP)&&(a6 HP HH))&&(a8 xK b9 uR))&&(a8 xK cP ww))&&((((a8 xK cU xL)&&(X (Y Hw) Hv zR Ar Ar))&&(X (Y HF) HE Hz v6 v6))&&(X (Y HT) Hs Hs vB uM)))&&((((X (Y HT) Hs Hs HH vy)&&(X (Y 0x6d164d68c64b3093884473c63452421c0) HU vR a3 a3))&&(X (Y HW) HV vR a3 a3))&&(a8 a3 b9 uM)))&&((((a8 a3 cP wi)&&(a8 a3 cY vy))&&(a8 a3 cU vu))&&(a8 a3 cZ xK)))=true:=by decide +kernel
lemma Qt:(((((((a8 a3 cW Ar)&&(a8 a3 dg v6))&&(a8 a3 cX vB))&&(a8 a3 dh HH))&&((((X (Y GE) GB xU v6 uM)&&(X (Y 0x69969144e64d64c64b6084472c66053421c0) CG vR v6 uM))&&(X (Y FC) FB xF v6 uM))&&(X (Y FA) Fz AU v6 xK)))&&((((X (Y 0x6d83cc2468847838027c1840) Hi Hi HH vy)&&(X (Y vL) Hg Hc uM uM))&&(X (Y 0x85e6d83cc2468847838027c10c0) In GY vu vu))&&(X (Y Iq) Ip AD a3 a3)))&&((((X (Y E7) EZ zR a3 a3)&&(X (Y GR) GQ zR a3 a3))&&(X (Y vL) Hg Hc a3 a3))&&(X (Y 0x89e89b6d880f3cc7c9246784603302181) Iu Ir a3 a3)))=true:=by decide +kernel
lemma Qu:(((((((X (Y 0x6da7196986d461361048f68c3883076866845030c1200) Iv xU a3 a3)&&(X (Y Ix) Iw wW a3 a3))&&(X (Y 0x5d55d45135114cf50e5cc30b3c94483875465054c33421c0) IC xF vu uM))&&(X (Y 0x5123c3302341380) wE wE vu uM))&&((((X (Y 0x5535514cf4ce38d50b3c94483874c53431c2) ID wr xK v6)&&(X (Y 0x5545d34d24914cf4ce48d34c449308207205503502381380) IH IE vu xK))&&(X (Y 0x8e28df8de8968d58947917907cf78e50c44a5894085c61c53442831024c0) IN II Dm vu))&&(X (Y 0x8de7955d451180f5cc5495084c74461c57c3342140) IP Hc xK uM)))&&((((X (Y 0x8e081f7de8cf44e34c30b8093882071c6185783302181040) vD IQ HH vB)&&(X (Y 0x81f8de7d77d55535cf54e50d4cc30b8093882072c6783302181140) IU Hc vU uM))&&(X (Y 0x81f8de5d55535cf54e50d4cc2072c6081140) IU Hc uM uM))&&(X (Y IV) CO v7 yH wc)))&&((((X (Y IW) uW uQ a3 a3)&&(X (Y wK) wJ uQ a3 a3))&&(X (Y IY) vD IQ a3 a3))&&(X (Y I9) IZ IQ a3 a3)))=true:=by decide +kernel
lemma Qv:(((((((X (Y IV) CO v7 a3 a3)&&(X (Y Jb) Ja uQ a3 a3))&&(X (Y 0x86081f5547d385248f7ce80d80c5430c23c17c0) Jc wE v6 uM))&&(X (Y 0x8e18e08178158548d385280f5ce48d48b3094c84c5343202201140) Jd wE v6 uM))&&((((a8 v6 cZ HO)&&(a6 HO xK))&&(a8 v6 dh Jh))&&(a6 Jh HH)))&&((((a8 v6 dj B8)&&(a8 v6 b9 xG))&&(a6 xG uM))&&(a8 v6 cP yH)))&&((((a8 v6 cU wc)&&(X (Y Jl) Jk Je Dm v6))&&(X (Y HW) HV vR wi uM))&&(X (Y 0x8e16da8ce84d80c6892487476c66822c1240) Jm uL wi uM)))=true:=by decide +kernel
lemma Qw:(((((((X (Y 0x8d48537d244e3cd3cc2c22411c0) Jn uZ wi uM)&&(X (Y 0x75a74f74c6c96c66853c2240) Jo vR a3 a3))&&(X (Y 0x81f7db7da7d98516cf7ce80d80c7cb2c96884476c66856423c1240) HK v7 HO Bh))&&(X (Y 0x65168b3c93876c53c2241) vZ vV HP Bh))&&((((a6 CY vu)&&(X (Y v5) vZ vV B7 CY))&&(X (Y HL) HK v7 ww wc))&&(a8 xK dj B7)))&&((((X (Y Jt) wz wz vu wi)&&(X (Y v5) vZ vV v6 wi))&&(X (Y v5) vZ vV Ar vU))&&(X (Y vC) vA uQ HH uM)))&&((((X (Y 0x8e18e081d8db7da8d88548137d248b7492486077466c22c1240) Ju xU HH wi)&&(X (Y Jt) wz wz vU xK))&&(X (Y wg) wf v7 a3 a3))&&(X (Y Jx) Jw uL a3 a3)))=true:=by decide +kernel
lemma Qx:(((((((X (Y 0x86081b6da7d968f3ce64d84c8087c76c66826413c0) Jy uL a3 a3)&&(a8 a3 dj vU))&&(X (Y Ax) Aw Au Gd Bi))&&(X (Y 0x69864e60d60c6886476063423411c0) zN uL v6 uM))&&((((a8 v6 cY zD)&&(a8 v6 di Gd))&&(X (Y Iq) Ip AD v6 v6))&&(X (Y Iq) Ip AD HH vy)))&&((((X (Y Fx) Fw AD HH vy)&&(a6 xI vU))&&(a6 xI wi))&&(X (Y 0x8a186081f85c89b7da81989185080e7cd70b2c92076c5684642241) JH yU JI xI)))&&((((X (Y 0x8e28a185f8d48938527d150f7ce50d44c34b4ca2894084c73c62c2281240) JJ uQ HH uM)&&(X (Y wV) wU vV vy uM))&&(X (Y 0x6d83cc246) JO JK HH vy))&&(X (Y 0x8e28a18a081d75c85b8da85181088f74e8cd88b84a8087477056c46823c1) JP yU JQ xI)))=true:=by decide +kernel
lemma Qy:(((((((X (Y Bw) Bu uQ xK uM)&&(X (Y JS) JR wW xK vy))&&(X (Y JV) JU BN HH xK))&&(X (Y JX) JW xU HH wi))&&((((X (Y 0x8e181d8dc71b89a8d989885481375248b60a6c92487076c62c2281240) JY xU HH wi)&&(a8 HH cZ HP))&&(a8 HH dg Jh))&&(a8 HH di JZ)))&&((((a6 JZ HH)&&(a8 HH dj J0))&&(a6 J0 HH))&&(a8 HH cP JI)))&&((((a6 JI HH)&&(a8 HH cU JQ))&&(a6 JQ HH))&&(X (Y J5) JB JB vU xK)))=true:=by decide +kernel
lemma Qz:(((((((X (Y J5) JB JB vu wi)&&(X (Y zY) zX v7 Cd Bm))&&(X (Y zY) zX v7 J7 B8))&&(X (Y 0x61659368d50c408707586) J8 BR Ar xK))&&((((X (Y CH) CG vR Ar uM)&&(a8 Ar cP J7))&&(X (Y Iq) Ip AD Ar Ar))&&(X (Y Fx) Fw AD Ar Ar)))&&((((X (Y JV) JU BN vB Bp)&&(X (Y Fx) Fw AD a3 a3))&&(X (Y 0x85e5523cc2468438027c1780) Kg Ke HH vy))&&(X (Y 0x3cc2467838027c1840) Hc Hc vB uM)))&&((((X (Y Ki) Kh wE uM vy)&&(X (Y 0x81f7de7955127cf4ce50d34c803502081380) Kj Kj xK uM))&&(X (Y 0x51354f50e4cd48c207081) Kn F2 xK v6))&&(X (Y 0x5134d25114cf3cd38c48b3494483873c63051c3182) Ko wr xK v6)))=true:=by decide +kernel
lemma QA:(((((((X (Y 0x7957d481385284f80e7cd78c2072465435024c1480) Kr F2 xK v6)&&(X (Y 0x7947d351280f7ce78d50c4c9388207306483302181) Ks F2 xK wi))&&(X (Y 0x8608557d481384f80e7cd54c3c93882075063c22414c0) Kt F2 xK wi))&&(X (Y 0x81f81e8155527cf3cc789246483302181) Ku IE xK xK))&&((((X (Y 0x85f8547d379248e38d4893873065030c2081380) Ha uZ xK uM)&&(X (Y 0x85f8547d35527ce78d54c5030c2081380) Kv uZ xK uM))&&(a8 xK cX Kz))&&(a6 Kz vB)))&&((((X (Y 0x8a081f5944d054f40e50d48c288207102081) KD Kw Dm xK)&&(X (Y 0x8e28a18e08dd8d96d885188d34b40a3093888473c68047837424412c0) KE FI a3 a3))&&(X (Y Ix) Iw wW KF xP))&&(X (Y HL) HK v7 KF xP)))&&((((X (Y 0x8a089f88f88c8498468047c23c1240) KG At KF xP)&&(X (Y JX) JW xU KF yH))&&(X (Y v5) vZ vV KK xR))&&(X (Y 0x8e185f8dd8dc85b8587d67536d24503cc58b4894c72c42411c0) wq wm KK wn)))=true:=by decide +kernel
lemma QB:(((((((X (Y 0x86085b6da85985180e7cc6cb3876866452421c0) HV vR HH uM)&&(X (Y 0x81d85a81168f80e8cc84b8087466c56823c0) KL vR HH uM))&&(a6 KK HH))&&(X (Y 0x8e28a18a08d689485381240e38d38c34b40a3093884c55844835021410c0) KO vp uX uR))&&((((X (Y 0x8a18dd89b8d98988567536d240d34b40a3094c55844831410c0) KP wm uX uR)&&(X (Y KR) KQ uQ uX xL))&&(X (Y KT) KS xF uX ED))&&(X (Y KZ) KY KU uX uX)))&&((((X (Y K5) K3 K0 K4 uX)&&(X (Y KR) KQ uQ xI uR))&&(X (Y KT) KS xF xI xG))&&(X (Y 0x75c7597186d451361250b60a4895082472062056845031010c0) K6 xU xI Ao)))&&((((X (Y 0x8e18dd89c71b8d98988567536d24d058d48c4cb58a4894c54845831410c0) KP wm xI uR)&&(X (Y 0x8e28a08d689485381240e38c30b40a3493881431410c0) KO vp xI vv))&&(X (Y KZ) KY KU xI xI))&&(X (Y K5) K3 K0 JQ xI)))=true:=by decide +kernel
lemma QC:(((((((X (Y 0x89f75b7192c92878458848c3802881) KY KU JI xI)&&(X (Y 0x8e08df8de80f44e34c34b7c94484474464458c32c2141140) IQ vD ED uX))&&(X (Y IY) vD IQ vB vB))&&(X (Y I9) IZ IQ vB vB))&&((((X (Y 0x8de5535cf54e50d4cc2c92072c68457837c2801140) IU Hc vB uM)&&(X (Y Bq) Bl uQ xK uM))&&(X (Y 0x86081f8578155d47d38127d150f3cd5cc5c94482072055433c20c11c0) Lb K8 vB xK))&&(X (Y Ld) Lc vp Kz vv)))&&((((X (Y 0x81f8de8177957d485351144f4ce54d5cc5495084c74463853033423c1140) IP Hc vB uM)&&(X (Y Jb) Ja uQ vB uM))&&(X (Y IW) uW uQ vB uM))&&(X (Y Jx) Jw uL vB uM)))&&((((X (Y 0x81144f8cd84c34b3093888074463c22c1240) Lf uL vB uM)&&(X (Y 0x86081f8524ce80c5423c17c0) Jc wE vB vy))&&(X (Y vx) vw vp vB vy))&&(X (Y Ld) Lc vp vB vy)))=true:=by decide +kernel
lemma QD:(((((((a8 vB b9 G2)&&(a6 G2 vB))&&(a8 vB cP Lg))&&(a6 Lg vB))&&((((a8 vB cU Lh)&&(a6 Lh vB))&&(a8 vB cV Li))&&(a6 Li vB)))&&((((a8 vB cZ Kz)&&(a6 Kz xK))&&(a8 vB dj uX))&&(X (Y 0x8e28a08df8de7975d55d45d151080f5ce50d44c34b4ca7c92c84c75c64452c48c31425c1140) Lo Je HH vB)))&&((((X (Y 0x8e07de44e34c1c62052432c21c11c0) IQ vD Lp uX)&&(X (Y CL) xA xA v6 wi))&&(X (Y Lr) Lq xU v6 vy))&&(X (Y 0x6da6d87506ce68d60c40b2ca3493882473064051443433020c1380) Ls At v6 vy)))=true:=by decide +kernel
lemma QE:(((((((X (Y Lv) Lu wW v6 uM)&&(X (Y 0x75944d34b3c93882c7306) Lw Ia v6 v6))&&(X (Y Ly) Lx Au v6 uM))&&(X (Y LE) LD CB v6 vu))&&((((X (Y wV) wU vV v6 wi)&&(X (Y Ai) AY C4 LK EC))&&(X (Y 0x8a08df5535905ce34b38a3c95884475454c3402281) LL vD Kz uX))&&(X (Y 0x71b7197d68958537928507cf88d78c103101) DW DW LM DS)))&&((((X (Y 0x8df75944d44b40a3883474c55845025c1) LP LN LQ xR)&&(X (Y vL) vK vD xI xI))&&(X (Y 0x8df7595d334b40a3c94475c55845434c1) LR vM xL xI))&&(X (Y wZ) wY wW wc xP)))&&((((X (Y CL) xA xA ww wc)&&(X (Y Ai) zZ uQ uM uM))&&(X (Y 0x5d35ce58d4cc2ca2c8207286144142081100) LT uL uM uM))&&(X (Y Ai) AY C4 uR uR)))=true:=by decide +kernel
lemma QF:(((((((X (Y zY) zX v7 uR vv)&&(X (Y C5) C4 AY xK uM))&&(a6 J7 wi))&&(X (Y Aq) Ap xU J7 J7))&&((((X (Y Aq) Ap xU CY Bg)&&(a6 Bj wi))&&(X (Y Aq) Ap xU GM Bj))&&(X (Y 0x71869671451271168f60e58b44a5094882c6485283182) LY wr Ar v6)))&&((((X (Y 0x61368d50c408707586) FM FM xK Ar)&&(X (Y Cz) Cy vV xK vU))&&(X (Y 0x5d245040e44a4083873464c5584502481140) L1 x3 xK vy))&&(X (Y xZ) yL y3 xK xK)))&&((((a8 xK di Gb)&&(X (Y Mc) Ie K0 Mb uX))&&(X (Y 0x71b7197187968958537d28507cf78d88c3c4343301400) DW DW wn DS))&&(X (Y Me) zR KU Md uX)))=true:=by decide +kernel
lemma QG:(((((((X (Y Me) zR KU vv xI)&&(X (Y Mc) Ie K0 Ao xI))&&(X (Y 0x85e6d83cc2468848438027c1840) GY In xP KF))&&(X (Y Jl) Jk Je vB vB))&&((((X (Y 0x85e6d83cc2468848437c1780) Ml Mj Ar Ar)&&(X (Y 0x85f85e85c71b7d67936d25904cd48c5894c7486103) Mm wm Ar Ar))&&(X (Y Mn) DU wm Ar Ar))&&(X (Y Mq) Mp Ii Ar Ar)))&&((((X (Y 0x5d35ce50d4cc2072c6081140) Mr uL uM uM)&&(X (Y CN) CM xU a3 a3))&&(X (Y 0x75934b40a3884474c55845025c1) Gp Gp Bp uM))&&(X (Y Mu) LD CB wi vu)))&&((((X (Y Mu) LD CB Ar Ar)&&(X (Y My) KY zR a3 a3))&&(X (Y 0x81f7db7da8516cf64e80d80c7cb2c96884476c66852430c23c1640) Mz HI xK vu))&&(X (Y 0x75b75a6d96d869451361268b509488207605483181) MA wh xK wi)))=true:=by decide +kernel
lemma QH:(((((((X (Y My) KY zR v6 v6)&&(X (Y 0x8e08df8dd8dc85b7198588167d47536d240e38d40c34b3093884074c51444835025810c0) KY zR HH vy))&&(X (Y LE) LD CB vU Ar))&&(X (Y My) KY zR vU vy))&&((((X (Y 0x8df7595d334b3c93884475c55435024c1) MH Mv a3 a3)&&(X (Y zF) MI wE Bh Bh))&&(X (Y 0x5944d054f40e50d48c102081) MI wE MJ Bh))&&(X (Y 0x6da658693692509608207686483181600) MK wh Ar xK)))&&((((X (Y 0x5494c7486) MN ML Cd Cd)&&(X (Y MP) MO wE G2 zC))&&(X (Y 0x85e85c71b7197d66d57935527906cd54c103101) MQ wm ED uR))&&(X (Y 0x8a059440e102) MR Kj uM uM)))&&((((X (Y zF) zL uZ uM uM)&&(X (Y MS) MQ wm uM uM))&&(X (Y Mn) DU wm uM uM))&&(a8 uM cV MJ)))=true:=by decide +kernel
lemma QI:(((((((a8 uM cZ uR)&&(a8 uM dh ED))&&(X (Y 0x7de65834c5845434814c0) DW DW Bp uM))&&(X (Y 0x8e089f89e4d145054f5ce40d58c5494c84474063853443c3142301100) MV Hc Bp uM))&&((((X (Y Bw) Bu uQ a3 a3)&&(X (Y Gz) Gy BY a3 a3))&&(X (Y Ly) Lx Au a3 a3))&&(X (Y 0x8e08dd8d96d881184d34b3093888073c67837424412c0) MZ FD a3 a3)))&&((((X (Y Lr) Lq xU a3 a3)&&(X (Y Lv) Lu wW a3 a3))&&(X (Y vL) DP IQ a3 a3))&&(X (Y 0x8a189d8db8d98988568147536d240e38c30b40a3493881431410c0) KU zR a3 a3)))&&((((X (Y 0x85e6d83cc246884843802780) M6 M2 a3 a3)&&(X (Y 0x6da6d168f64e44b2c93c84473c52430c23c1) Nh wr a3 a3))&&(X (Y 0x6d3612609488207503681200) Ni yG a3 a3))&&(X (Y 0x8a081f59555358f54e4cd48c288207102081) Nq Hc a3 a3)))=true:=by decide +kernel
lemma QJ:(((((((X (Y 0x8e07de44e34c2c82052431421811c0) Nz Hc wi uM)&&(X (Y 0x86085e81b85a7988548137926ce68d60c4894c82475065034820c14c0) NA uQ wi uM))&&(X (Y 0x75b75a8d485381274e6cd68c30b3893482c72463853433021410c0) KQ uQ wi uM))&&(X (Y 0x7955d180f50c8c95c84471c61c57c33424c0) wL Kw uM xK))&&((((X (Y wZ) wY wW a3 a3)&&(X (Y Ct) Cs Au a3 a3))&&(a8 a3 di Dm))&&(X (Y 0x85e85c71b6587d65957906cd54c5845834814c0) MQ wm Md uR)))&&((((X (Y MS) MQ wm wn wn)&&(X (Y HF) HE Hz vy vy))&&(X (Y MS) MQ wm vy vy))&&(X (Y Ki) Kj Kj vy uM)))&&((((X (Y 0x85e6d85523cc8438027c1780) NT Hz a3 a3)&&(X (Y 0x86079b79a85481379248f4ce6cd50c6886073c65034820c14c0) NU uQ a3 a3))&&(X (Y MP) MO wE vy uM))&&(a8 vy cV Md)))=true:=by decide +kernel
lemma QK:(((((((X (Y Oh) Og zR vu vu)&&(X (Y 0x8e081f7de7955d34d24917cf5ce4cd34c5494c8487446205803142081380) Oi Hc xK uM))&&(X (Y 0x81f7de7955127cf4ce50d34c8c95c8447206205803502081380) wL Kw vu xK))&&(X (Y 0x7db85a6998576d58146538127d14ce3cd6cc6853c35420c1640) Oj K8 vu xK))&&((((X (Y 0x8e185e8dd79a8d981885481379261144f48e48c7486c74463c2381300) Ok xU wc xP)&&(X (Y 0x8e18de8db8d98578147936d23cd0c1) Ol Br vu vu))&&(X (Y 0x85f7de6d96d87d58147938523cd3cc8438027c1780) NT Hz vu vu))&&(X (Y Lv) Lu wW vu vy)))&&((((X (Y 0x7597585d244f3ce4493c83873464c5543502481140) Ou Op vu wi)&&(X (Y Ow) Ov Om vu vu))&&(X (Y 0x8e085e8dd8dc6d88578565528115cf74e78c80a7897485c64443c3382300) Ox F4 vu wi))&&(X (Y 0x8e18df8dd8db6d98d88558147d375244f3ce44d4493c83873464c5483502541140) Oy Op vu wi)))&&((((X (Y 0x81e5123c3302341380) Kj Kj vu uM)&&(a6 CX vu))&&(a8 vu cX Lh))&&(a6 Lh vu)))=true:=by decide +kernel
lemma QL:(((((((X (Y 0x81f7d551354f50e4cd48c809388207306783302181) OD Hc vy uM)&&(X (Y OG) OF Nm xK vy))&&(X (Y Mq) Mp Ii Bp uM))&&(X (Y OG) OF Nm Ar Ar))&&((((X (Y OK) NP NP HH xK)&&(X (Y OK) NP NP vB Bp))&&(X (Y 0x75b75a6d97586975545d35d261148f6ce4493c83873466c55430c2241140) Ou Op vU Ar))&&(X (Y Lv) Lu wW vU Ar)))&&((((X (Y JS) JR wW a3 a3)&&(X (Y 0x75a6d86975d4613552507686205503681) OL wh vU wi))&&(X (Y 0x85f6d98d78558147d37923cd0c1) OO Oa vU vU))&&(X (Y 0x54f4ce50d48c081) wE wE MJ Bh)))&&((((X (Y Ki) Kh wE G2 GF)&&(X (Y MS) MQ wm uR uR))&&(X (Y 0x6d56d469250f54e6cd50c6896085475063434824811c0) OQ F2 uM xK))&&(X (Y 0x85f7958547d35527ce78d54c0c2081) Kv uZ uM uM)))=true:=by decide +kernel
lemma QM:(((((((a8 uM dg xG)&&(X (Y 0x85f7db6d985585485264f3ce54d80c7c86c76866425413c0) OU uQ a3 a3))&&(X (Y Oh) Og zR a3 a3))&&(X (Y 0x8e07de5d35d25d15ce34c5494c84874462052431421811c0) Oi Hc a3 a3))&&((((X (Y Ow) Ov Om a3 a3)&&(X (Y 0x8de75b7597587d77958148535d28457c3802781140) OX Nj a3 a3))&&(X (Y Bq) Bl uQ a3 a3))&&(X (Y 0x8dd85b8d98588147536d244f44e4483c73864c54835021410c0) OY xU a3 a3)))&&((((X (Y 0x8e18de8dd8dc85b85965879179074f74d34c6ca4473c62851441830c11c0) OZ wW a3 a3)&&(a8 a3 cV Bp))&&(X (Y 0x8a18a085f89b8998987d66d481385280f80d80c7c46c25413c0) Pc zR a3 a3))&&(X (Y 0x8e28a07de45040e34c2881c62052c4243102181040) vK IQ a3 a3)))&&((((X (Y 0x8e28a081f7de5d55535d144f5ce44d58c30b44a3c95483874c64053432821c0) LL IQ a3 a3)&&(h7 vM 11 14 uX))&&(h7 wz 10 14 v4))&&(h7 wQ 11 14 wR)))=true:=by decide +kernel
lemma QN:(((((((h7 xA 10 14 vW)&&(h7 vD 10 14 xI))&&(h7 yL 10 14 xR))&&(h7 DG 12 14 vU))&&((((h7 DP 10 14 DQ)&&(h7 DW 11 14 DS))&&(h7 C4 10 14 EC))&&(h7 EQ 11 14 EH)))&&((((a6 EO Dm)&&(h7 DP 10 14 F7))&&(h7 Ip 10 14 KF))&&(h7 wz 10 14 KK)))&&((((h7 K3 11 14 K4)&&(h7 K3 11 14 JQ))&&(h7 KY 10 14 JI))&&(h7 IQ 10 14 ED)))=true:=by decide +kernel
lemma QO:(((((((h7 Lo 11 14 HH)&&(h7 IQ 10 14 Lp))&&(h7 LF 11 14 Pj))&&(a6 Pj v6))&&((((h7 CU 11 14 LK)&&(h7 LF 11 14 wc))&&(h7 LF 11 14 yH))&&(a6 yH v6)))&&((((h7 LF 11 14 xG)&&(h7 LF 11 14 v6))&&(h7 LL 10 14 Kz))&&(h7 DW 11 14 LM)))&&((((h7 LP 11 14 LQ)&&(h7 LR 11 14 xL))&&(h7 xA 10 14 ww))&&(h7 AY 10 14 uR)))=true:=by decide +kernel
lemma QP:(((((h7 DG 12 14 xK)&&(h7 Ie 11 14 Mb))&&(((h7 DW 11 14 wn)&&(h7 zR 10 14 Md))&&(h7 zR 10 14 vv)))&&(((h7 Ie 11 14 Ao)&&(h7 GY 11 14 xP))&&(h7 Mg 12 14 vy)))&&(((h7 Jk 11 14 vB)&&(h7 Nw 12 14 vu))&&(h7 NB 12 14 wi)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QQ:(((((((a5 uL 16769 12358 uN 0 0 6 [] dk uM)&&(a5 uQ uS uT uU 528 561 8 [] uV uR))&&(a5 uZ vm vn vo 0 0 5 [] dk uM))&&(a5 vp vq vr vs 16 18 8 [] [(uZ,6)] uR))&&((((a5 vp vq vr vs 16 18 8 [] [(uZ,6)] vv)&&(a5 uQ uS uT uU 16912 18993 8 [] vz vy))&&(a5 vD vE vF vG vI vJ 10 [] vH uX))&&(a5 vM vN vO vQ 16 16 11 [] [(vK,11)] uX)))&&((((a5 vR vS 6212 uN 0 0 6 [] dk uM)&&(a5 vV vX vY uU 16 17 8 [] [(vT,7)] vW))&&(a5 v7 wd 14406 we 16 17 8 [] [(vR,7)] wc))&&(a5 wh wj wk uN 0 0 5 [] dk wi)))&&((((a5 wm wo wp we 16 18 8 [] [(wl,6)] wn)&&(a5 wr wt 35340 uN 0 0 5 [] dk v6))&&(a5 wv wx wy we 16 18 8 [] [(wu,6)] ww))&&(a5 wz wA wB wC vI vJ 10 [] wD v4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QR:(((((((a5 wE vm wF wG 16 18 8 [] [(uZ,6)] uR)&&(a5 wL wM wN wO 16912 19026 11 [] wP uX))&&(a5 vV vX vY uU 16 18 8 [] [(wT,6)] wc))&&(a5 wW wX 12370 uU 16 18 8 [] [(wl,6)] wn))&&((((a5 xA xB xC xD vI vJ 10 [] xE vW)&&(a5 xF vS 39500 uU 16 17 8 [] [(vR,7)] xG))&&(a5 uQ uS uT uU 16 18 8 [] [(uZ,6)] xL))&&(a5 vD vE vF vG vI vJ 10 [] xM xI)))&&((((a5 wW wX 12370 uU 16 17 8 [] [(xN,7)] xP)&&(a5 xU xV xW we 528 561 8 [] xX xP))&&(a5 x3 yA yB uU 16 17 8 [] [(uO,7)] xP))&&(a5 xF vS 39500 uU 16 16 7 [] [(vR,7)] xP)))&&((((a5 yG yI yJ uU 16 17 7 [] [(yF,6)] yH)&&(a5 yL yM yN wC yP yQ 10 [] yO xR))&&(a5 yR yS yT xD 16 16 9 [] [(uQ,9)] vy))&&(a5 x3 yA yB uU 16 16 7 [] [(uO,7)] vy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QS:(((((((a5 xU xV xW we 16 16 7 [] [(uO,7)] vy)&&(a5 yU yV 10262 uU 16 16 7 [] [(vT,7)] vU))&&(a5 wW wX 12370 uU 16 16 7 [] [(xN,7)] vy))&&(a5 xF vS 39500 uU 16 16 7 [] [(vR,7)] uM))&&((((a5 y3 y4 y5 wC yP zB 9 [] zA vy)&&(a5 vp vq vr vs 16 18 8 [] [(uZ,6)] zC))&&(a5 vp vq vr vs 16 18 8 [] [(uZ,6)] zD))&&(a5 xU xV xW we 16 17 8 [] [(xT,7)] yH)))&&((((a5 xU xV xW we 16 16 7 [] [(xT,7)] wi)&&(a5 uL 16769 12358 uN 0 0 5 [] dk a3))&&(a5 zR zS zT xD 16 16 9 [] [(vp,9)] zC))&&(a5 zR zS zT xD 16 16 9 [cZ] [(vp,9)] zD)))&&((((a5 zR zS zT xD 16 16 9 [dg,cZ] [(vp,9)] zE)&&(a5 zR zS zT xD 16 16 9 [di,dg,cZ] [(zH,9)] xP))&&(a5 zR zS zT xD zV zW 9 [b9,di,dg,cZ] zU vy))&&(a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] xP)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QT:(((((((a5 Aj Ak Al Am 16912 17968 9 [] An vy)&&(a5 xU xV xW we 528 561 8 [] xX Ao))&&(a5 uQ uS uT uU 16 17 8 [] [(uL,7)] vv))&&(a5 xU xV xW we 16912 19025 8 [] As wn))&&((((a5 At 83329 12374 we 16 16 7 [] [(uL,7)] vy)&&(a5 Au Av 6228 uU 16 16 7 [] [(vR,7)] uM))&&(a5 vR vS 6212 uN 0 0 5 [] dk a3))&&(a5 v7 wd 14406 we vI vJ 7 [] AB a3)))&&((((a5 AD AE AF xD AH AI 9 [] AG vy)&&(a5 AJ AK AL vQ 16 17 11 [] [(yR,10)] zC))&&(a5 AJ AK AL vQ 16 17 11 [cZ] [(yR,10)] zD))&&(a5 AJ AK AL vQ 16 17 11 [dg,cZ] [(yR,10)] zE)))&&((((a5 AJ AK AL vQ yP yQ 11 [di,dg,cZ] AM xP)&&(a5 AJ AK AL vQ vI AO 11 [b9,di,dg,cZ] AN vv))&&(a5 AJ AK AL vQ vI AQ 11 [cU,b9,di,dg,cZ] AP wn))&&(a5 AJ AK AL vQ zV AS 11 [cW,cU,b9,di,dg,cZ] AR vy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QU:(((((((a5 uQ uS uT uU 528 561 8 [] uV uM)&&(a5 xF vS 39500 uU 16 16 7 [] [(vR,7)] v6))&&(a5 AU AV AW uU 16 16 7 [] [(Az,7)] xK))&&(a5 AY AZ A6 xD vI Ba 9 [] A7 uM))&&((((a5 Bc Bd Be Bf 16 16 10 [] [(AY,10)] xK)&&(a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] Bg))&&(a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] Bh))&&(a5 uQ uS uT uU 16 18 8 [] [(uL,6)] Bi)))&&((((a5 uQ uS uT uU 16 17 7 [] [(uL,6)] wi)&&(a5 AY AZ A6 xD 16 16 9 [] [(v7,9)] Bg))&&(a5 AY AZ A6 xD 16 16 9 [b9] [(v7,9)] Bi))&&(a5 AY AZ A6 xD 16 16 9 [cU,b9] [(uQ,9)] Bj)))&&((((a5 AY AZ A6 xD 16 16 9 [cV,cU,b9] [(uQ,9)] Ao)&&(a5 AY AZ A6 xD 16912 19025 9 [cY,cV,cU,b9] Bk wi))&&(a5 Bc Bd Be Bf 16 16 10 [] [(AY,10)] vU))&&(a5 Br Bs Bt wC 16 16 9 [] [(Bl,9)] Bp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QV:(((((((a5 wh wj wk uN 0 0 5 [] dk xK)&&(a5 wW wX 12370 uU 16 17 7 [] [(wl,6)] Ar))&&(a5 By Bz BA BB 16 16 8 [] [(wY,8)] vU))&&(a5 Br Bs Bt wC 16912 17968 9 [] BG vu))&&((((a5 BJ BK BL uU 16 17 7 [] [(BH,6)] Ar)&&(a5 y3 y4 y5 wC 16 16 8 [] [(BM,8)] xK))&&(a5 BN BO BP xD 16 16 8 [] [(Bu,8)] vU))&&(a5 BR BS BT vs 16 16 6 [] [(BQ,6)] a3)))&&((((a5 BY BZ B6 vQ 16 17 10 [] [(Bl,9)] Bm)&&(a5 BY BZ B6 vQ 16 16 10 [cY] [(Bn,10)] B7))&&(a5 BY BZ B6 vQ 16 16 10 [cZ,cY] [(Br,10)] B8))&&(a5 BY BZ B6 vQ 16 17 10 [dg,cZ,cY] [(Bu,9)] Bv)))&&((((a5 BY BZ B6 vQ 16912 19025 10 [di,dg,cZ,cY] B9 xR)&&(a5 BY BZ B6 vQ 16 16 10 [b9,di,dg,cZ,cY] [(Br,10)] vW))&&(a5 BY BZ B6 vQ Cb Cc 10 [cU,b9,di,dg,cZ,cY] Ca vU))&&(a5 Au Av 6228 uU 16 17 8 [] [(vR,7)] Bg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QW:(((((((a5 Au Av 6228 uU 16 17 8 [] [(vR,7)] Bh)&&(a5 Au Av 6228 uU 16 18 8 [] [(vR,6)] Bm))&&(a5 Au Av 6228 uU 16 16 6 [] [(vR,6)] a3))&&(a5 Ck Cl Cm vG 16 16 9 [] [(Au,9)] Bg))&&((((a5 Ck Cl Cm vG 16 16 9 [cP] [(Au,9)] Bh)&&(a5 Ck Cl Cm vG 16 16 9 [cU,cP] [(Aw,9)] Cd))&&(a5 Ck Cl Cm vG 528 593 9 [cW,cU,cP] Cn xP))&&(a5 Ck Cl Cm vG Cb Cp 9 [cY,cW,cU,cP] Co uM)))&&((((a5 vV vX vY uU 528 561 8 [] Cr xR)&&(a5 vV vX vY uU 528 561 8 [] Cr wi))&&(a5 xA xB xC xD 16912 17968 9 [] Cu wi))&&(a5 Cv wx Cw vo 0 0 5 [] dk a3)))&&((((a5 vV vX vY uU 16912 18993 8 [] Cx vU)&&(a5 xA xB xC xD 16 16 9 [] [(wU,9)] Ar))&&(a5 CB CC CD wC 16912 17968 9 [] CE vu))&&(a5 wW wX 12370 uU 16 16 6 [] [(xN,6)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QX:(((((((a5 xA xB xC xD zV CK 9 [] CJ vu)&&(a5 AY AZ A6 xD AH CS 9 [] CR vu))&&(a5 CU CV CW vQ 16 17 11 [] [(Br,10)] Bh))&&(a5 CU CV CW vQ 16 17 11 [b9] [(xA,10)] Bi))&&((((a5 CU CV CW vQ 16 17 11 [cP,b9] [(Br,10)] CX)&&(a5 CU CV CW vQ 16 17 11 [cV,cP,b9] [(xA,10)] CY))&&(a5 CU CV CW vQ vI C0 11 [cW,cV,cP,b9] CZ xL))&&(a5 CU CV CW vQ vI AQ 11 [cZ,cW,cV,cP,b9] C1 wc)))&&((((a5 CU CV CW vQ zV C3 11 [dg,cZ,cW,cV,cP,b9] C2 vu)&&(a5 C8 Da 14418 vG vI Ba 8 [] Db a3))&&(a5 Dc Dd De Bf vI Dh 10 [] Df vU))&&(a5 Au Av 6228 uU 16 18 8 [] [(vR,6)] Bi)))&&((((a5 Au Av 6228 uU 16 17 8 [] [(vR,7)] B8)&&(a5 BR BS BT vs 16 17 8 [] [(BQ,7)] xL))&&(a5 Ck Cl Cm vG 16 16 9 [] [(Au,9)] Bh))&&(a5 Ck Cl Cm vG 16 16 9 [b9] [(Au,9)] Bi)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QY:((((((a5 Ck Cl Cm vG 16 16 9 [cP,b9] [(Aw,9)] CY)&&(a5 Ck Cl Cm vG 16 16 9 [cW,cP,b9] [(BU,9)] vv))&&(a5 Ck Cl Cm vG Cb Dl 9 [cY,cW,cP,b9] Dk vu))&&(((a5 xF vS 39500 uU 16 16 6 [] [(vR,6)] a3)&&(a5 Dp Cl Dq vQ yP Ds 10 [] Dr Dm))&&(a5 Du DA DB vG yP DD 8 [] DC a3)))&&(((a5 DG DH DI DJ 16 16 12 [] [(AJ,12)] Bm)&&(a5 DG DH DI DJ 16 17 12 [cY] [(Bc,11)] B7))&&(a5 DG DH DI DJ 16 17 12 [cZ,cY] [(Bc,11)] B8)))&&(((a5 DG DH DI DJ 16 17 12 [dg,cZ,cY] [(Bc,11)] Bv)&&(a5 DG DH DI DJ yP DL 12 [di,dg,cZ,cY] DK xR))&&(a5 DG DH DI DJ 16 16 12 [b9,di,dg,cZ,cY] [(CU,12)] vW)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma QZ:((((a5 DG DH DI DJ DN DO 12 [cU,b9,di,dg,cZ,cY] DM vU)&&(a5 DW DX DY DZ 16912 19026 11 [] EA DS))&&(a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] vv))&&(a5 xF vS 39500 uU 16 16 7 [] [(vR,7)] ED))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Q8:(((((((a5 C4 EE De xD vI EG 10 [] EF EC)&&(a5 EI EJ EK EL 0 0 5 [] dk vu))&&(a5 EN EP Cw wG 16 17 7 [] [(EM,6)] EO))&&(a5 EQ ER ES DZ vI EU 11 [] ET EH))&&((((a5 Du DA DB vG 528 592 9 [] EW wi)&&(a5 zR zS zT xD 16912 17968 9 [] EY vu))&&(a5 At 83329 12374 we 16 17 8 [] [(uL,7)] Bh))&&(a5 At 83329 12374 we 16 18 8 [] [(uL,6)] Bi)))&&((((a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] zD)&&(a5 AD AE AF xD 16 16 9 [] [(At,9)] Bh))&&(a5 AD AE AF xD 16 16 9 [b9] [(At,9)] Bi))&&(a5 AD AE AF xD 16 16 9 [cP,b9] [(zX,9)] CY)))&&((((a5 AD AE AF xD 16 16 9 [cW,cP,b9] [(zH,9)] vv)&&(a5 AD AE AF xD AH E9 9 [cY,cW,cP,b9] E8 vu))&&(a5 xU xV xW we 16 16 6 [] [(xT,6)] a3))&&(a5 AD AE AF xD vI Ba 8 [] Fy a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Q9:(((((((a5 AU AV AW uU 16 16 6 [] [(Az,6)] a3)&&(a5 FD FE FG xD 16912 17968 8 [] FH a3))&&(a5 FI FJ FK vQ 528 528 9 [] FL a3))&&(a5 FM FN FO xD 16 16 7 [] [(Ap,7)] a3))&&((((a5 FQ FR FT xD 16 16 7 [] [(FP,7)] a3)&&(a5 FU FV FW Bf 16912 17968 9 [] FX a3))&&(a5 FY vS FZ F0 16 16 8 [] [(xF,8)] uM))&&(a5 F2 16769 45646 vs 16 16 7 [] [(uL,7)] vy)))&&((((a5 F4 F5 F6 vG 16 16 8 [] [(F3,8)] wi)&&(a5 Du DA DB vG 16 16 9 [] [(vV,9)] vU))&&(a5 Ga EJ Gc uU 16 18 8 [] [(EI,6)] Gb))&&(a5 y3 y4 y5 wC 16 17 8 [] [(yY,7)] Dm)))&&((((a5 Gh Gi Gj BB 16912 17968 8 [] Gk a3)&&(a5 Gm BS Gn Am 528 528 7 [] Go a3))&&(a5 Gp Gq Gr Bf 16 16 10 [] [(DE,10)] Gb))&&(a5 Gp Gq Gr Bf 16 17 10 [cZ] [(Ga,9)] Gd)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ra:(((((((a5 Gp Gq Gr Bf 16 16 10 [dg,cZ] [(Du,10)] Bv)&&(a5 Gp Gq Gr Bf 16 17 10 [dj,dg,cZ] [(EB,9)] F7))&&(a5 Gp Gq Gr Bf Cb Gu 10 [b9,dj,dg,cZ] Gs Dm))&&(a5 zR zS zT xD 16 16 9 [] [(BC,9)] v6))&&((((a5 wm wo wp we 16 18 8 [] [(zL,6)] uR)&&(a5 uQ uS uT uU 16 16 6 [] [(uL,6)] a3))&&(a5 zR zS zT xD vI vJ 8 [] Gv a3))&&(a5 BY BZ B6 vQ 16 16 10 [] [(zR,10)] zE)))&&((((a5 BY BZ B6 vQ 16 16 10 [cY] [(Bn,10)] Gb)&&(a5 BY BZ B6 vQ 16 16 10 [cZ,cY] [(zR,10)] Gd))&&(a5 BY BZ B6 vQ 16 17 10 [dj,dg,cZ,cY] [(wm,9)] F7))&&(a5 BY BZ B6 vQ 16 16 10 [b9,dj,dg,cZ,cY] [(zR,10)] EH)))&&((((a5 BY BZ B6 vQ zV Gx 10 [cU,b9,dj,dg,cZ,cY] Gw Dm)&&(a5 FI FJ FK vQ 16 16 10 [] [(AD,10)] vy))&&(a5 At 83329 12374 we 528 561 8 [] GA xP))&&(a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] zC)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rb:(((((((a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] zD)&&(a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] GF))&&(a5 FD FE FG xD 16 16 9 [] [(F2,9)] zC))&&(a5 FD FE FG xD 16 16 9 [cZ] [(F2,9)] zD))&&((((a5 FD FE FG xD 16 16 9 [dg,cZ] [(F2,9)] GF)&&(a5 FD FE FG xD 16 16 9 [dh,dg,cZ] [(zX,9)] xP))&&(a5 FD FE FG xD Cb GK 9 [b9,dh,dg,cZ] GJ vy))&&(a5 wm wo wp we 16 18 8 [] [(wl,6)] Cd)))&&((((a5 wm wo wp we 16 17 7 [] [(wl,6)] Ar)&&(a5 zR zS zT xD 16 16 9 [] [(BC,9)] Cd))&&(a5 zR zS zT xD 16 16 9 [b9] [(wm,9)] CY))&&(a5 zR zS zT xD 16 16 9 [cU,b9] [(BC,9)] GM)))&&((((a5 zR zS zT xD 16 16 9 [cV,cU,b9] [(wm,9)] wn)&&(a5 zR zS zT xD zV zW 9 [cY,cV,cU,b9] GP Ar))&&(a5 GS GT GU xD 16 16 8 [] [(yW,8)] vy))&&(a5 F4 F5 F6 vG 16 16 8 [] [(yY,8)] vy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rc:(((((((a5 GW Av 39516 Am 16 16 8 [] [(xF,8)] uM)&&(a5 GY AE GZ Bf vI Ba 10 [] G0 vy))&&(a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] Bg))&&(a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] Bh))&&((((a5 F2 16769 45646 vs 16 17 8 [] [(uL,7)] xP)&&(a5 Hc Hd He F0 16 16 9 [] [(F2,9)] Bg))&&(a5 Hc Hd He F0 16 16 9 [cP] [(F2,9)] Bh))&&(a5 Hc Hd He F0 16 16 9 [cU,cP] [(G1,9)] G2)))&&((((a5 Hc Hd He F0 16 16 9 [cX,cU,cP] [(F2,9)] xP)&&(a5 Hc Hd He F0 16912 20082 9 [cY,cX,cU,cP] Hf uM))&&(a5 Hi Hj Hk Hl 16 17 12 [] [(FI,11)] zC))&&(a5 Hi Hj Hk Hl 16 17 12 [cZ] [(FI,11)] zD)))&&((((a5 Hi Hj Hk Hl 16 17 12 [dg,cZ] [(FI,11)] GF)&&(a5 Hi Hj Hk Hl 16 17 12 [dh,dg,cZ] [(FI,11)] zE))&&(a5 Hi Hj Hk Hl yP Hn 12 [di,dh,dg,cZ] Hm xP))&&(a5 Hi Hj Hk Hl vI Hp 12 [b9,di,dh,dg,cZ] Ho wn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rd:(((((((a5 Hi Hj Hk Hl DN Hr 12 [cW,b9,di,dh,dg,cZ] Hq vy)&&(a5 Hs Ht Hu DZ 16 16 10 [] [(Hc,10)] uM))&&(a5 Hs Ht Hu DZ 16 16 10 [] [(Hv,10)] wi))&&(a5 Hs Ht Hu DZ 528 528 10 [] Hx vy))&&((((a5 Hz HA HB vG vI HD 9 [] HC vu)&&(a5 Hs Ht Hu DZ 16 16 10 [] [(HE,10)] vu))&&(a5 HI wd 47694 BB 16 16 8 [] [(v7,8)] vu))&&(a5 Hz HA HB vG 16 16 7 [] [(BC,7)] a3)))&&((((a5 F2 16769 45646 vs 16 16 6 [] [(uL,6)] xK)&&(a5 wE vm wF wG 16 16 6 [] [(uZ,6)] uM))&&(a5 Hs Ht Hu DZ 16 16 10 [] [(Hv,10)] zC))&&(a5 Hs Ht Hu DZ 16 16 10 [cY] [(Hv,10)] HO)))&&((((a5 Hs Ht Hu DZ 16 16 10 [dg,cY] [(Hv,10)] HP)&&(a5 Hs Ht Hu DZ 16 16 10 [dh,dg,cY] [(Hc,10)] uR))&&(a5 Hs Ht Hu DZ 16 16 10 [b9,dh,dg,cY] [(Hv,10)] ww))&&(a5 Hs Ht Hu DZ 16 16 10 [cP,b9,dh,dg,cY] [(HE,10)] xL)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Re:(((((((a5 Hs Ht Hu DZ Cb HR 10 [cU,cP,b9,dh,dg,cY] HQ xK)&&(a5 Hs Ht Hu DZ 16 16 10 [] [(Hv,10)] Ar))&&(a5 Hz HA HB vG 16 16 9 [] [(BC,9)] v6))&&(a5 Hs Ht Hu DZ 528 528 10 [] HS v6))&&((((a5 Hs Ht Hu DZ HY HZ 10 [dh,cX,dg,cW,cZ,cU,cY,cP,b9] HX a3)&&(a5 Hi Hj Hk Hl 16 16 11 [] [(Hs,11)] xK))&&(a5 xU xV xW we 16 16 7 [] [(uO,7)] uM))&&(a5 Ia Ib Ic we 16 16 7 [] [(CG,7)] v6)))&&((((a5 FD FE FG xD yP zB 9 [] Id v6)&&(a5 FI FJ FK vQ 16 16 10 [] [(FD,10)] v6))&&(a5 Ie If Ig Bf 16 16 10 [] [(Hv,10)] v6))&&(a5 Hi Hj Hk Hl 528 528 11 [] Ih v6)))&&((((a5 Ii Ij Ik Bf 16 16 10 [] [(Hg,10)] uM)&&(a5 Hi Hj Hk Hl 528 528 11 [] Il uM))&&(a5 Hi Hj Hk Hl 528 561 11 [] Im wi))&&(a5 GY AE GZ Bf 16 16 10 [] [(AD,10)] vu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rf:(((((((a5 Hi Hj Hk Hl 528 528 11 [] Io vu)&&(a5 Hc Hd He F0 16 17 7 [] [(uL,6)] a3))&&(a5 Ir Is It wC 16 16 7 [] [(FB,7)] a3))&&(a5 Hi Hj Hk Hl Iz IA 11 [cU,cP,b9,dh,dg,cZ,cY] Iy a3))&&((((a5 Dc Dd De Bf 16912 17968 10 [] IB Dm)&&(a5 IE IF IG vs 16 16 6 [] [(ID,6)] xK))&&(a5 II AZ IJ IK yP IM 10 [] IL vu))&&(a5 IQ IS IT vG 16 16 9 [] [(wJ,9)] vB)))&&((((a5 IQ IS IT vG vI EG 8 [] IX a3)&&(a5 Je Jf Jg IK 16 16 10 [] [(IP,10)] HO))&&(a5 Je Jf Jg IK 16 16 10 [cZ] [(vD,10)] Jh))&&(a5 Je Jf Jg IK 16 16 10 [dh,cZ] [(IU,10)] B8)))&&((((a5 Je Jf Jg IK 16 16 10 [dj,dh,cZ] [(IU,10)] xG)&&(a5 Je Jf Jg IK 16 17 10 [b9,dj,dh,cZ] [(CO,9)] yH))&&(a5 Je Jf Jg IK 16 17 10 [cP,b9,dj,dh,cZ] [(CO,9)] wc))&&(a5 Je Jf Jg IK Cb Jj 10 [cU,cP,b9,dj,dh,cZ] Ji v6)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rg:(((((((a5 wz wA wB wC Cb Jq 9 [] Jp wi)&&(a5 vV vX vY uU 16 18 8 [] [(wT,6)] Bh))&&(a5 vV vX vY uU 16 18 8 [] [(wT,6)] CY))&&(a5 wv wx wy we 16 16 6 [] [(Cv,6)] a3))&&((((a5 wz wA wB wC 16 16 9 [] [(HK,9)] HO)&&(a5 wz wA wB wC 16 16 9 [dg] [(vZ,9)] HP))&&(a5 wz wA wB wC 16 16 9 [dh,dg] [(vZ,9)] B7))&&(a5 wz wA wB wC 16 16 9 [dj,dh,dg] [(HK,9)] ww)))&&((((a5 wz wA wB wC yP Js 9 [cP,dj,dh,dg] Jr xK)&&(a5 wz wA wB wC 16 16 9 [] [(vZ,9)] v6))&&(a5 wz wA wB wC 16 16 9 [] [(vZ,9)] Ar))&&(a5 wz wA wB wC 528 560 9 [] Jv HH)))&&((((a5 wz wA wB wC 16 16 9 [] [(vA,9)] vB)&&(a5 wz wA wB wC DN JA 9 [dj,cX,dh,cW,dg,cU,cZ,cP] Jz a3))&&(a5 JB JC JD Bf 16 16 10 [] [(wz,10)] xK))&&(a5 At 83329 12374 we 16 17 8 [] [(uL,7)] zD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rh:(((((((a5 At 83329 12374 we 16 18 8 [] [(uL,6)] HO)&&(a5 AD AE AF xD 16 16 9 [] [(At,9)] zD))&&(a5 AD AE AF xD 16 16 9 [cY] [(At,9)] HO))&&(a5 AD AE AF xD 16 16 9 [cZ,cY] [(Aw,9)] Gd))&&((((a5 AD AE AF xD 16 16 9 [di,cZ,cY] [(zX,9)] wc)&&(a5 AD AE AF xD yP JF 9 [cU,di,cZ,cY] JE v6))&&(a5 JB JC JD Bf 16 16 10 [] [(Ip,10)] v6))&&(a5 yU yV 10262 uU 528 561 8 [] JG xI)))&&((((a5 vV vX vY uU 16 17 7 [] [(vT,6)] uM)&&(a5 JK JL JM JN 16 16 8 [] [(wU,8)] vy))&&(a5 BN BO BP xD 528 560 9 [] JT xK))&&(a5 JB JC JD Bf 16 17 11 [] [(Ip,10)] HP)))&&((((a5 JB JC JD Bf 16 17 11 [cZ] [(Ip,10)] Jh)&&(a5 JB JC JD Bf 16 17 11 [dg,cZ] [(Ip,10)] JZ))&&(a5 JB JC JD Bf 16 17 11 [di,dg,cZ] [(Fw,10)] J0))&&(a5 JB JC JD Bf yP DD 11 [dj,di,dg,cZ] J1 JI)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ri:(((((((a5 JB JC JD Bf yP DD 11 [cP,dj,di,dg,cZ] J2 JQ)&&(a5 JB JC JD Bf DN J4 11 [cU,cP,dj,di,dg,cZ] J3 HH))&&(a5 JB JC JD Bf 528 528 10 [] J6 wi))&&(a5 v7 wd 14406 we 16 17 8 [] [(uL,7)] Bm))&&((((a5 v7 wd 14406 we 16 17 8 [] [(vR,7)] B8)&&(a5 BR BS BT vs 16 16 7 [] [(BQ,7)] xK))&&(a5 AD AE AF xD 16 16 9 [] [(zX,9)] Cd))&&(a5 AD AE AF xD 16 16 9 [b9] [(zX,9)] J7)))&&((((a5 AD AE AF xD 16 16 9 [cU,cP,b9] [(wW,9)] wn)&&(a5 AD AE AF xD Cb Jj 9 [cY,cU,cP,b9] J9 Ar))&&(a5 JB JC JD Bf 528 528 10 [] Ka Ar))&&(a5 BN BO BP xD 16 16 9 [] [(Bu,9)] Bp)))&&((((a5 JB JC JD Bf 528 528 10 [] Kb vB)&&(a5 JB JC JD Bf vI Kd 10 [cX,cW,cU,cP,dj,dh,dg,cZ] Kc a3))&&(a5 Ke uS Kf F0 16 16 9 [] [(uQ,9)] vy))&&(a5 F2 16769 45646 vs 16 18 8 [] [(uL,6)] HO)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rj:(((((((a5 wE vm wF wG 16 16 6 [] [(uZ,6)] vy)&&(a5 Kj Kk Kl Km 16 17 8 [] [(Kh,7)] uM))&&(a5 F2 16769 45646 vs 16 16 6 [] [(uL,6)] v6))&&(a5 Kp IF Kq vs 16 16 6 [] [(Ko,6)] xK))&&((((a5 F2 16769 45646 vs 16 16 6 [] [(uL,6)] wi)&&(a5 Kw Kx Ky wO 16 16 10 [] [(Ke,10)] zC))&&(a5 Kw Kx Ky wO 16 17 10 [cY] [(F2,9)] HO))&&(a5 Kw Kx Ky wO 16 16 10 [dg,cY] [(Kg,10)] HP)))&&((((a5 Kw Kx Ky wO 16 16 10 [dh,dg,cY] [(Hc,10)] uR)&&(a5 Kw Kx Ky wO 16 17 10 [b9,dh,dg,cY] [(uQ,9)] xL))&&(a5 Kw Kx Ky wO 16 16 10 [cU,b9,dh,dg,cY] [(Hc,10)] Kz))&&(a5 Kw Kx Ky wO KB KC 10 [cX,cU,b9,dh,dg,cY] KA xK)))&&((((a5 Ip KH KI xD vI vJ 10 [] KJ KF)&&(a5 wz wA wB wC vI KN 10 [] KM KK))&&(a5 KU KV KW xD vI EG 10 [] KX uX))&&(a5 K0 K1 K2 Bf 16 16 11 [] [(KY,11)] uX)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rk:(((((((a5 KU KV KW xD yP zB 10 [] K7 xI)&&(a5 K0 K1 K2 Bf 16 16 11 [] [(KY,11)] xI))&&(a5 K8 K9 La JN 16 16 9 [] [(Bl,9)] xK))&&(a5 vp vq vr vs 16 16 6 [] [(uZ,6)] vy))&&((((a5 Je Jf Jg IK 16 17 11 [] [(vD,10)] G2)&&(a5 Je Jf Jg IK 16 17 11 [b9] [(vD,10)] Lg))&&(a5 Je Jf Jg IK 16 17 11 [cP,b9] [(vD,10)] Lh))&&(a5 Je Jf Jg IK 16 17 11 [cU,cP,b9] [(IZ,10)] Li)))&&((((a5 Je Jf Jg IK yP Lk 11 [cV,cU,cP,b9] Lj Kz)&&(a5 Je Jf Jg IK yP DD 11 [cZ,cV,cU,cP,b9] Ll uX))&&(a5 Je Jf Jg IK DN Ln 11 [dj,cZ,cV,cU,cP,b9] Lm vB))&&(a5 wW wX 12370 uU 16 16 7 [] [(xN,7)] uM)))&&((((a5 Lz LA LB wC AH AI 9 [] LC v6)&&(a5 LF LG LH vQ DN LJ 11 [] LI v6))&&(a5 CU CV CW vQ 16 16 11 [] [(AY,11)] LK))&&(a5 LN yM LO DZ 16 16 11 [] [(yL,11)] xR)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rl:(((((((a5 vM vN vO vQ 16 16 11 [] [(vK,11)] xI)&&(a5 xA xB xC xD yP zB 10 [] LS wc))&&(a5 C4 EE De xD vI KN 10 [] LU uR))&&(a5 LV LW LX BB 16 16 9 [] [(Bl,9)] xK))&&((((a5 Aj Ak Al Am 16 16 9 [] [(zZ,9)] uM)&&(a5 xU xV xW we 16 17 8 [] [(uO,7)] uR))&&(a5 xU xV xW we 16 17 8 [] [(xT,7)] J7))&&(a5 xU xV xW we 16 17 8 [] [(uO,7)] Bg)))&&((((a5 xU xV xW we 16 17 8 [] [(xT,7)] Bj)&&(a5 FM FN FO xD 16 16 9 [] [(Ap,9)] J7))&&(a5 FM FN FO xD 16 16 9 [cP] [(Ap,9)] CY))&&(a5 FM FN FO xD 16 16 9 [cU,cP] [(Ap,9)] GM)))&&((((a5 FM FN FO xD 16 16 9 [cV,cU,cP] [(Ap,9)] wn)&&(a5 FM FN FO xD zV L0 9 [cY,cV,cU,cP] LZ Ar))&&(a5 L2 L3 L4 wC 16 16 8 [] [(L1,8)] xK))&&(a5 DG DH DI DJ 16 16 12 [] [(AJ,12)] zC)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rm:(((((((a5 DG DH DI DJ 16 17 12 [cY] [(Bc,11)] HO)&&(a5 DG DH DI DJ 16 17 12 [dg,cY] [(Bc,11)] Gb))&&(a5 DG DH DI DJ 16 17 12 [di,dg,cY] [(Bc,11)] B7))&&(a5 DG DH DI DJ vI L6 12 [dj,di,dg,cY] L5 uR))&&((((a5 DG DH DI DJ zV Ma 12 [b9,dj,di,dg,cY] L9 xK)&&(a5 In KH Mf Bf 16 16 11 [] [(Ip,11)] KF))&&(a5 Mg Mh Mi Hl 16 16 12 [] [(AJ,12)] vy))&&(a5 Mj Mk 45658 wC 16 16 8 [] [(wW,8)] Ar)))&&((((a5 Ii Ij Ik Bf yP DD 10 [] Mo Ar)&&(a5 Gp Gq Gr Bf DN Mt 10 [] Ms uM))&&(a5 Mv Mw Mx Bf 16 16 10 [] [(LD,10)] wi))&&(a5 Mv Mw Mx Bf 16 16 10 [] [(wz,10)] vu)))&&((((a5 CB CC CD wC 16 16 9 [] [(wU,9)] Ar)&&(a5 Mv Mw Mx Bf 16 16 10 [] [(LD,10)] Ar))&&(a5 Mv Mw Mx Bf 16 16 10 [] [(vD,10)] vB))&&(a5 vV vX vY uU 16 16 6 [] [(vT,6)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rn:(((((((a5 Mv Mw Mx Bf Cb MC 10 [] MB xK)&&(a5 Mv Mw Mx Bf 528 528 10 [] MD v6))&&(a5 Mv Mw Mx Bf 528 528 10 [] ME HH))&&(a5 Mv Mw Mx Bf 528 528 10 [] MF vU))&&((((a5 Mv Mw Mx Bf vI Kd 10 [dj,dh,dg,cZ,cX,cW,cU,cP] MG a3)&&(a5 wE vm wF wG 16 18 8 [] [(uZ,6)] Bh))&&(a5 ML MM 45642 uU 16 18 8 [] [(MK,6)] Cd))&&(a5 wE vm wF wG 16 18 8 [] [(uZ,6)] zC)))&&((((a5 wm wo wp we 16 16 6 [] [(zL,6)] uM)&&(a5 DW DX DY DZ 16 17 10 [] [(MI,9)] Bh))&&(a5 DW DX DY DZ 16 17 10 [cU] [(MI,9)] MJ))&&(a5 DW DX DY DZ 16 17 10 [cV,cU] [(MN,9)] Cd)))&&((((a5 DW DX DY DZ 16 17 10 [cW,cV,cU] [(MO,9)] G2)&&(a5 DW DX DY DZ 16 17 10 [cX,cW,cV,cU] [(wm,9)] uR))&&(a5 DW DX DY DZ 16 17 10 [cZ,cX,cW,cV,cU] [(MQ,9)] ED))&&(a5 DW DX DY DZ vI MU 10 [dh,cZ,cX,cW,cV,cU] MT uM)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ro:((((((a5 BN BO BP xD 16 16 7 [] [(Bu,7)] a3)&&(a5 BY BZ B6 vQ 528 560 9 [] MW a3))&&(a5 Ck Cl Cm vG zV MY 8 [] MX a3))&&(((a5 Lz LA LB wC zV M1 8 [] M0 a3)&&(a5 M2 M3 M4 wC 528 528 7 [] M5 a3))&&(a5 Na Nb Nc DJ Nf Ng 11 [] Nd a3)))&&(((a5 wr wt 35340 uN 0 0 4 [] dk a3)&&(a5 yG yI yJ uU 16 16 5 [] [(Nh,5)] a3))&&(a5 Nj Nk Nl vG 16 17 7 [] [(Ni,6)] a3)))&&((((a5 Nm Nn No DZ 16912 18992 9 [] Np a3)&&(a5 y3 y4 y5 wC 16 16 7 [] [(xU,7)] a3))&&(a5 Nr Ns Nt Nu vI HD 10 [] Nv a3))&&(a5 Nw CV Nx Ny 16 16 12 [] [(CU,12)] vu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rp:(((((((a5 NB NC ND Hl NF NH 12 [] NE wi)&&(a5 EQ ER ES DZ 16 16 10 [] [(AD,10)] vy))&&(a5 xA xB xC xD 16 16 9 [] [(v7,9)] Bg))&&(a5 xA xB xC xD 16 16 9 [cP] [(v7,9)] Bh))&&((((a5 xA xB xC xD 16 16 9 [cU,cP] [(zX,9)] Cd)&&(a5 xA xB xC xD 16 16 9 [cW,cU,cP] [(v7,9)] xP))&&(a5 xA xB xC xD yP NJ 9 [cY,cW,cU,cP] NI uM))&&(a5 EQ ER ES DZ 528 528 10 [] NK uM)))&&((((a5 EQ ER ES DZ 16 16 10 [] [(xA,10)] xK)&&(a5 EQ ER ES DZ 528 528 10 [] NL wi))&&(a5 EQ ER ES DZ 16 16 10 [] [(xA,10)] v6))&&(a5 EQ ER ES DZ 528 528 10 [] NM vu)))&&((((a5 EQ ER ES DZ 16 16 10 [] [(Ck,10)] Dm)&&(a5 EQ ER ES DZ 528 528 10 [] NM Ar))&&(a5 EQ ER ES DZ zV NO 10 [cW,di,cU,dg,cP,cZ,b9,cY] NN a3))&&(a5 NP NQ NR Nu 16 16 11 [] [(wL,11)] uM)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rq:(((((((a5 wE vm wF wG 16 18 8 [] [(uZ,6)] GF)&&(a5 Hz HA HB vG 528 561 8 [] NS vy))&&(a5 wm wo wp we 16 16 6 [] [(zL,6)] vy))&&(a5 Nj Nk Nl vG 16 17 8 [] [(MQ,7)] vy))&&((((a5 NV NW NX IK 16 17 10 [] [(wE,9)] zC)&&(a5 NV NW NX IK 16 16 10 [cZ] [(Hz,10)] zD))&&(a5 NV NW NX IK 16 17 10 [dg,cZ] [(wE,9)] GF))&&(a5 NV NW NX IK 16 16 10 [dh,dg,cZ] [(Hz,10)] vv)))&&((((a5 NV NW NX IK 16 17 10 [cU,dh,dg,cZ] [(MQ,9)] Md)&&(a5 NV NW NX IK 16 17 10 [cV,cU,dh,dg,cZ] [(MQ,9)] wn))&&(a5 NV NW NX IK zV NZ 10 [cW,cV,cU,dh,dg,cZ] NY vy))&&(a5 NP NQ NR Nu 16 16 11 [] [(NV,11)] vy)))&&((((a5 Oa Ob Oc Bf 528 528 10 [] Od vu)&&(a5 Oe Bs Of DZ 16 16 10 [] [(Br,10)] vu))&&(a5 Om On Oo xD 16 16 8 [] [(Lu,8)] vu))&&(a5 Op Oq Os xD 528 528 8 [] Ot wi)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rr:(((((((a5 NP NQ NR Nu 16 17 12 [] [(Oa,11)] Bh)&&(a5 NP NQ NR Nu 16 17 12 [b9] [(Oa,11)] CX))&&(a5 NP NQ NR Nu 16 17 12 [cV,b9] [(Oa,11)] CY))&&(a5 NP NQ NR Nu 16 17 12 [cW,cV,b9] [(Oe,11)] Lh))&&((((a5 NP NQ NR Nu vI Hp 12 [cX,cW,cV,b9] Oz xL)&&(a5 NP NQ NR Nu yP Js 12 [cZ,cX,cW,cV,b9] OA wc))&&(a5 NP NQ NR Nu Nf OC 12 [dg,cZ,cX,cW,cV,b9] OB vu))&&(a5 Nm Nn No DZ 528 528 10 [] OE vy)))&&((((a5 NP NQ NR Nu 16 16 11 [] [(OF,11)] xK)&&(a5 Oe Bs Of DZ 16 16 10 [] [(Br,10)] Bp))&&(a5 NP NQ NR Nu 528 528 11 [] OH Bp))&&(a5 NV NW NX IK 528 528 10 [] OI v6)))&&((((a5 NP NQ NR Nu 16 16 11 [] [(NV,11)] v6)&&(a5 Nm Nn No DZ 16 16 10 [] [(Hv,10)] Ar))&&(a5 NP NQ NR Nu 528 528 11 [] OJ Ar))&&(a5 Op Oq Os xD 16 17 8 [] [(xU,7)] Ar)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rs:((((((a5 Oa Ob Oc Bf Cb ON 10 [] OM vU)&&(a5 NP NQ NR Nu 528 528 11 [] OP vU))&&(a5 Nj Nk Nl vG 16 17 8 [] [(MQ,7)] uM))&&(((a5 NV NW NX IK 16 16 10 [] [(Hz,10)] Bh)&&(a5 NV NW NX IK 16 17 10 [cU] [(wE,9)] MJ))&&(a5 NV NW NX IK 16 17 10 [cV,cU] [(BC,9)] Cd)))&&(((a5 NV NW NX IK 16 17 10 [cW,cV,cU] [(Kh,9)] G2)&&(a5 NV NW NX IK 16 17 10 [cX,cW,cV,cU] [(MQ,9)] uR))&&(a5 NV NW NX IK 16 16 10 [cZ,cX,cW,cV,cU] [(Hz,10)] xG)))&&(((a5 NV NW NX IK Cb OT 10 [dg,cZ,cX,cW,cV,cU] OR uM)&&(a5 NV NW NX IK Cb OW 9 [b9] OV a3))&&(a5 Om On Oo xD 16 16 7 [] [(Lu,7)] a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rt:(a5 NP NQ NR Nu KB Pb 11 [dj,cX,dh,cW,dg,cV,cZ,cU,cY,b9] Pa a3)=true:=by decide +kernel
lemma dl:V uL uM 6:=b8 (G (G Pt)) (G (G PB)) a4 (G (G QQ))
lemma dm:V uO uM 6:=Z (G (G PZ)) dl
lemma dn:V uQ uR 8:=b8 (H (G Pt)) (H (G PB)) (I (b5 (H (G PZ)) dl) (I (b5 (H (G PZ)) dm) a4)) (H (G QQ))
lemma dp:V uW uX 8:=Z (F (G PZ)) dn
lemma dq:V uZ uM 5:=b8 (F (G Pt)) (F (G PB)) a4 (F (G QQ))
lemma dr:V vp uR 8:=b8 (E (G Pt)) (E (G PB)) (I (b5 (H (G PZ)) dq) a4) (E (G QQ))
lemma ds:V vt uX 8:=Z (E (G PZ)) dr
lemma dt:V uZ vu 5:=Z (G (H PZ)) dq
lemma du:V vp vv 8:=b8 (E (G Pt)) (E (G PB)) (I (b5 (H (H PZ)) dt) a4) (G (H QQ))
lemma dv:V vw uX 8:=Z (F (H PZ)) du
lemma dw:V uL vy 6:=Z (E (H PZ)) dl
lemma dx:V uO vy 6:=Z (G (F PZ)) dl
lemma dy:V uZ vy 5:=Z (H (F PZ)) dq
lemma dz:V uQ vy 8:=b8 (H (G Pt)) (G (H PB)) (I dw (I dx (I dy a4))) (H (H QQ))
lemma dB:V vA vB 8:=Z (F (F PZ)) dz
lemma dC:V vD uX 10:=b8 (G (H Pt)) (H (H PB)) (b3 dp ds dv (b5 (E (F PZ)) dB) a4) (F (H QQ))
lemma dF:V vR uM 6:=b8 (F (H Pt)) (E (H PB)) a4 (G (F QQ))
lemma dG:V vT vU 6:=Z (H (E PZ)) dF
lemma dL:V vV vW 8:=b8 (E (H Pt)) (G (F PB)) (I (b5 (F (E PZ)) dG) a4) (H (F QQ))
lemma dN:V vR v6 6:=Z (G (G Qa)) dF
lemma dP:V v7 wc 8:=b8 (G (F Pt)) (H (F PB)) (I (b5 (H (G Qa)) dN) a4) (F (F QQ))
lemma dR:V wh wi 5:=b8 (H (F Pt)) (F (F PB)) a4 (E (F QQ))
lemma dS:V wl vy 5:=Z (E (G Qa)) dR
lemma dT:V wm wn 8:=b8 (F (F Pt)) (E (F PB)) (I (b5 (G (H Qa)) dS) a4) (G (E QQ))
lemma dV:V wr v6 5:=b8 (E (F Pt)) (G (E PB)) a4 (H (E QQ))
lemma dW:V wu wi 5:=Z (F (H Qa)) dV
lemma ea:V wE uR 8:=b8 (F (E Pt)) (E (E PB)) (I (b5 (H (G PZ)) dq) a4) (G (G QR))
lemma ed:V wJ vB 8:=Z (E (F Qa)) dz
lemma eh:V wT vu 5:=Z (F (E Qa)) dR
lemma ei:V vV wc 8:=b8 (E (H Pt)) (H (G PC)) (I (b5 (E (E Qa)) eh) a4) (F (G QR))
lemma ek:V wW wn 8:=b8 (G (G Pu)) (F (G PC)) (I (b5 (G (H Qa)) dS) a4) (E (G QR))
lemma en:V xF xG 8:=b8 (F (G Pu)) (G (H PC)) (I (b5 (F (G Qb)) dN) a4) (H (H QR))
lemma er:V uZ xK 5:=Z (H (H Qb)) dq
lemma es:V uQ xL 8:=b8 (H (G Pt)) (H (H PC)) (I (b5 (F (H Qb)) er) a4) (F (H QR))
lemma ev:V vD xI 10:=b8 (G (H Pt)) (F (H PC)) (b3 (Z (E (G Qb)) en) (Z (G (H Qb)) en) (Z (E (H Qb)) es) (Z (G (F Qb)) du) a4) (E (H QR))
lemma ew:V xN uM 6:=Z (H (F Qb)) dl
lemma ex:V wW xP 8:=b8 (G (G Pu)) (E (H PC)) (I (b5 (F (F Qb)) ew) a4) (G (F QR))
lemma ey:V xQ xR 8:=Z (E (F Qb)) ex
lemma ez:V xT vy 6:=Z (G (E Qb)) dF
lemma eB:V xU xP 8:=b8 (E (G Pu)) (G (F PC)) (I (b5 (H (E Qb)) dx) (I (b5 (H (E Qb)) ez) a4)) (H (F QR))
lemma eJ:V yK xR 7:=Z (E (G Qc)) (b8 (H (H Pu)) (E (F PC)) (I (b5 (F (G Qc)) (Z (H (G Qc)) dR)) a4) (G (E QR)))
lemma eK:V yL xR 10:=b8 (F (H Pu)) (G (E PC)) (I ey (b3 (Z (F (E Qb)) eB) (Z (E (E Qb)) (b8 (G (H Pu)) (H (F PC)) (I (b5 (H (E Qb)) dx) a4) (F (F QR)))) (Z (G (G Qc)) (b8 (F (G Pu)) (F (F PC)) (I (b5 (F (F Qb)) dF) a4) (E (F QR)))) eJ a4)) (H (E QR))
lemma eL:V yR vy 9:=b8 (E (H Pu)) (H (E PC)) (I dz a4) (F (E QR))
lemma eM:V x3 vy 7:=b8 (G (H Pu)) (F (E PC)) (I dx a4) (E (E QR))
lemma eN:V xU vy 7:=b8 (E (G Pu)) (E (E PC)) (I dx a4) (G (G QS))
lemma eP:V yW vy 7:=Z (G (H Qc)) (b8 (G (F Pu)) (G (G PD)) (I dG a4) (H (G QS)))
lemma eR:V wW vy 7:=b8 (G (G Pu)) (H (G PD)) (I (Z (H (H Qc)) dl) a4) (F (G QS))
lemma eS:V yX vy 7:=Z (F (H Qc)) eR
lemma eT:V xF uM 7:=b8 (F (G Pu)) (F (F PC)) (I dF a4) (E (G QS))
lemma eU:V yY vy 7:=Z (E (H Qc)) eT
lemma eV:V y3 vy 9:=b8 (H (F Pu)) (F (G PD)) (I eM (b3 eN eP eS eU a4)) (G (H QS))
lemma eY:V vp zD 8:=b8 (E (G Pt)) (E (G PB)) (I (b5 (F (F Qc)) (Z (H (F Qc)) dq)) a4) (F (H QS))
lemma fa:V xT wi 6:=Z (G (E Qc)) dF
lemma fb:V xU yH 8:=b8 (E (G Pu)) (E (G PD)) (I (b5 (F (G Qc)) fa) a4) (E (H QS))
lemma fc:V zH xP 8:=Z (H (E Qc)) fb
lemma fd:V xU wi 7:=b8 (E (G Pu)) (G (H PD)) (I fa a4) (G (F QS))
lemma fe:V zH vy 7:=Z (F (E Qc)) fd
lemma ff:V zJ vy 7:=Z (E (E Qc)) eT
lemma fg:V zL vy 5:=Z (G (G Qd)) dq
lemma fh:V zM vy 5:=Z (H (G Qd)) dV
lemma fj:V uL a3 5:=b8 (G (G Pt)) (H (H PD)) a4 (H (F QS))
lemma fk:V zN a3 5:=Z (F (G Qd)) fj
lemma fl:V zP a3 5:=Z (E (G Qd)) fj
lemma fm:V zR vy 9:=j8 (c7 cZ (G (H Qd)) (c0 (a9 (F (F Pu)) (F (H PD))) (I (b8 (E (G Pt)) (E (G PB)) (I (b5 (G (F Qc)) er) a4) (H (H QS))) a4) (F (F QS))) (c7 dg (H (H Qd)) (c0 (a9 (F (F Pu)) (F (H PD))) (I eY a4) (E (F QS))) (c7 di (F (H Qd)) (c0 (a9 (F (F Pu)) (F (H PD))) (I (Z (E (F Qc)) eY) a4) (G (E QS))) (c7 b9 (E (H Qd)) (c0 (a9 (F (F Pu)) (E (H PD))) (I fc a4) (H (E QS))) (c0 (a9 (F (F Pu)) (G (F PD))) (b3 fe ff dy fg (b3 dS fh (b7 4031 fk) (b7 4031 fl) a4)) (F (E QS)))))))
lemma fo:V v7 xP 8:=b8 (G (F Pt)) (H (F PD)) (I (b5 (F (F Qb)) dl) a4) (E (E QS))
lemma fp:V zX xP 8:=Z (G (F Qd)) fo
lemma fq:V zZ vy 8:=Z (H (F Qd)) dz
lemma ft:V xU Ao 8:=b8 (E (G Pu)) (G (F PC)) (I (b5 (E (F Qd)) dx) (I (b5 (E (F Qd)) ez) a4)) (H (G QT))
lemma fu:V zH vv 8:=Z (G (E Qd)) ft
lemma fw:V Ap wn 8:=Z (F (E Qd)) fb
lemma fx:V wh Ar 5:=Z (E (E Qd)) dR
lemma fy:V xU wn 8:=b8 (E (G Pu)) (G (E PD)) (I (b5 (G (H Qa)) ez) (I (b5 (G (G Qe)) fx) (I (b5 (G (H Qa)) fh) a4))) (E (G QT))
lemma fz:V At vy 7:=b8 (G (E Pu)) (H (E PD)) (I dw a4) (G (H QT))
lemma fB:V Au uM 7:=b8 (H (E Pu)) (F (E PD)) (I dF a4) (H (H QT))
lemma fC:V Aw vy 7:=Z (H (G Qe)) fB
lemma fD:V vR a3 5:=b8 (F (H Pt)) (E (E PD)) a4 (F (H QT))
lemma fE:V vT a3 5:=Z (F (G Qe)) fD
lemma fF:V Az a3 5:=Z (E (G Qe)) fj
lemma fG:V v7 a3 7:=b8 (G (F Pt)) (G (G PE)) (b3 fD fE fj fF a4) (E (H QT))
lemma fH:V zX a3 7:=Z (G (H Qe)) fG
lemma fI:V AD vy 9:=b8 (F (E Pu)) (H (G PE)) (I fz (I eP (b3 fe eR fC (b7 4031 fH) a4))) (G (F QT))
lemma fJ:V AJ vy 11:=j8 (c7 cZ (G (H Qd)) (c0 (a9 (E (E Pu)) (F (G PE))) (I (b5 (H (H Qe)) eL) a4) (H (F QT))) (c7 dg (H (H Qd)) (c0 (a9 (E (E Pu)) (F (G PE))) (I (b5 (F (H Qe)) eL) a4) (F (F QT))) (c7 di (F (H Qd)) (c0 (a9 (E (E Pu)) (F (G PE))) (I (b5 (E (H Qe)) eL) a4) (E (F QT))) (c7 b9 (E (H Qd)) (c0 (a9 (E (E Pu)) (E (G PE))) (I (b5 (H (E Qb)) eL) (b3 (b5 (H (E Qb)) eV) (b5 (H (E Qb)) fm) ex fp a4)) (G (E QT))) (c7 cU (G (F Qe)) (c0 (a9 (E (E Pu)) (G (H PE))) (b3 (b5 (H (E Qd)) (b8 (E (F Pu)) (F (F PD)) (I fq (I eR (I eS a4))) (G (G QT)))) (Z (F (F Qd)) en) fu (b8 (H (G Pt)) (E (F PD)) (I (b5 (H (E Qd)) dw) a4) (F (G QT))) a4) (H (E QT))) (c7 cW (H (F Qe)) (c0 (a9 (E (E Pu)) (H (H PE))) (b3 fw dT fy ek a4) (F (E QT))) (c0 (a9 (E (E Pu)) (F (H PE))) (b3 fI eV fm dz (b3 fq eR eU ff a4)) (E (E QT)))))))))
lemma fK:V uQ uM 8:=b8 (H (G Pt)) (H (G PB)) (I dl (I dm a4)) (G (G QU))
lemma fL:V xF v6 7:=b8 (F (G Pu)) (F (F PC)) (I dN a4) (H (G QU))
lemma fN:V Az xK 6:=Z (E (F Qe)) dl
lemma fP:V AU xK 7:=b8 (G (G Pv)) (E (H PE)) (I fN a4) (F (G QU))
lemma fR:V AY uM 9:=b8 (H (G Pv)) (G (F PE)) (b3 fK (Z (F (F Qe)) fL) (Z (G (E Qe)) fP) (b7 4094 fG) a4) (E (G QU))
lemma fS:V AY xK 9:=Z (H (E Qe)) fR
lemma fT:V Bc xK 10:=b8 (F (G Pv)) (H (F PE)) (I fS a4) (G (H QU))
lemma fU:V v7 Bg 8:=b8 (G (F Pt)) (H (F PD)) (I (b5 (F (E Qe)) dl) a4) (H (H QU))
lemma fV:V v7 Bh 8:=b8 (G (F Pt)) (H (F PD)) (I (b5 (E (E Qe)) dl) a4) (F (H QU))
lemma fX:V uQ Bi 8:=b8 (H (G Pt)) (F (F PE)) (I (b7 4089 fj) a4) (E (H QU))
lemma fZ:V uQ wi 7:=b8 (H (G Pt)) (E (F PE)) (I (b7 4093 fj) a4) (G (F QU))
lemma f1:V vT wi 6:=Z (E (G Qf)) dF
lemma f2:V AY wi 9:=j8 (c7 b9 (G (H Qf)) (c0 (a9 (H (G Pv)) (G (E PE))) (I fU a4) (H (F QU))) (c7 cU (H (H Qf)) (c0 (a9 (H (G Pv)) (G (E PE))) (I (Z (G (G Qf)) fV) a4) (F (F QU))) (c7 cV (F (H Qf)) (c0 (a9 (H (G Pv)) (H (E PE))) (I (Z (H (G Qf)) fX) a4) (E (F QU))) (c7 cY (E (H Qf)) (c0 (a9 (H (G Pv)) (H (E PE))) (I (b5 (E (F Qd)) dz) a4) (G (E QU))) (c0 (a9 (H (G Pv)) (F (E PE))) (I fZ (I (Z (F (G Qf)) dl) (I f1 a4))) (H (E QU)))))))
lemma ga:V AY vU 9:=Z (G (F Qf)) f2
lemma gb:V Bc vU 10:=b8 (F (G Pv)) (H (F PE)) (I ga a4) (F (E QU))
lemma gf:V Bn xK 9:=Z (F (F Qf)) eV
lemma gg:V Bl Bp 8:=Z (E (F Qf)) dz
lemma gh:V Br Bp 9:=b8 (E (G Pv)) (E (E PE)) (I gg a4) (E (E QU))
lemma gj:V Bu Bv 8:=Z (H (E Qf)) fX
lemma gk:V wh xK 5:=b8 (H (F Pt)) (F (F PB)) a4 (G (G QV))
lemma gl:V wl Ar 5:=Z (F (E Qf)) gk
lemma gm:V wW Ar 7:=b8 (G (G Pu)) (G (G PF)) (I gl a4) (H (G QV))
lemma gn:V wY vU 7:=Z (E (E Qf)) gm
lemma gq:V Bu vU 7:=Z (G (G Qg)) fZ
lemma gr:V BC vu 8:=Z (H (G Qg)) fK
lemma gu:V BE vu 7:=Z (F (G Qg)) eN
lemma gv:V wY vu 7:=Z (E (G Qg)) eR
lemma gw:V Br vu 9:=b8 (E (G Pv)) (F (G PF)) (I gr (I gu (I gv a4))) (E (G QV))
lemma gx:V BH Ar 5:=Z (G (H Qg)) gk
lemma gy:V BJ Ar 7:=b8 (H (H Pv)) (E (G PF)) (I gx a4) (G (H QV))
lemma gA:V y3 xK 8:=b8 (H (F Pu)) (G (H PF)) (I (Z (H (H Qg)) gy) a4) (H (H QV))
lemma gB:V Bn vU 8:=Z (F (H Qg)) gA
lemma gC:V BN vU 8:=b8 (F (H Pv)) (H (H PF)) (I gq a4) (F (H QV))
lemma gD:V Bl vU 7:=Z (E (H Qg)) fZ
lemma gE:V BQ a3 5:=Z (G (F Qg)) fD
lemma gF:V BR a3 6:=b8 (E (H Pv)) (F (H PF)) (I gE a4) (E (H QV))
lemma gG:V BU a3 6:=Z (H (F Qg)) gF
lemma gH:V BW vU 5:=Z (F (F Qg)) dR
lemma gJ:V BY vU 10:=j8 (c7 cY (G (E Qg)) (c0 (a9 (G (F Pv)) (E (H PF))) (I (Z (H (F Qf)) fX) a4) (G (F QV))) (c7 cZ (H (E Qg)) (c0 (a9 (G (F Pv)) (G (F PF))) (I (b5 (F (E Qg)) gf) a4) (H (F QV))) (c7 dg (E (E Qg)) (c0 (a9 (G (F Pv)) (H (F PF))) (I (b5 (G (G Qh)) (Z (G (E Qf)) gh)) a4) (F (F QV))) (c7 di (H (G Qh)) (c0 (a9 (G (F Pv)) (F (F PF))) (I gj a4) (E (F QV))) (c7 b9 (F (G Qh)) (c0 (a9 (G (F Pv)) (E (F PF))) (I (b5 (E (G Qh)) (b8 (G (H Pv)) (H (G PF)) (I gn a4) (F (G QV)))) (I (b5 (E (G Qh)) gq) (I eJ a4))) (G (E QV))) (c7 cU (G (H Qh)) (c0 (a9 (G (F Pv)) (H (F PF))) (I (b5 (H (H Qh)) gw) a4) (H (E QV))) (c0 (a9 (G (F Pv)) (G (E PF))) (I gB (I gC (I gD (b3 gn (b7 2047 gG) gH (Z (E (F Qg)) dR) a4)))) (F (E QV)))))))))
lemma gL:V Au Bh 8:=b8 (H (E Pu)) (H (E PF)) (I (b5 (E (E Qe)) dF) a4) (G (G QW))
lemma gP:V Au a3 6:=b8 (H (E Pu)) (E (E PF)) (I fD a4) (F (G QW))
lemma gQ:V Cf a3 6:=Z (G (F Qh)) gP
lemma gR:V Cg a3 5:=Z (H (F Qh)) fD
lemma gS:V Ch a3 5:=Z (F (F Qh)) fD
lemma gT:V Cj a3 5:=Z (E (F Qh)) fD
lemma gU:V Ck uM 9:=j8 (c7 cP (G (E Qh)) (c0 (a9 (H (F Pv)) (G (G PG))) (I (b8 (H (E Pu)) (H (E PF)) (I (b5 (F (E Qe)) dF) a4) (E (E QV))) a4) (E (G QW))) (c7 cU (H (E Qh)) (c0 (a9 (H (F Pv)) (G (G PG))) (I gL a4) (G (H QW))) (c7 cW (F (E Qh)) (c0 (a9 (H (F Pv)) (H (G PG))) (I (Z (F (H Qh)) (b8 (H (E Pu)) (F (E PF)) (I (b7 1983 fD) a4) (H (G QW)))) a4) (H (H QW))) (c7 cY (E (E Qh)) (c0 (a9 (H (F Pv)) (F (G PG))) (I (b5 (H (E Qb)) fC) (I (b5 (F (F Qb)) dF) a4)) (F (H QW))) (c0 (a9 (H (F Pv)) (E (G PG))) (I fB (I dF (I (Z (E (H Qh)) dF) (b3 (b7 4094 gQ) (b7 4094 gR) (b7 4094 gS) (b7 4094 gT) a4)))) (E (H QW)))))))
lemma gV:V Cq vU 6:=Z (G (G Qi)) dF
lemma gW:V vV xR 8:=b8 (E (H Pt)) (G (H PG)) (I (b5 (E (G Qh)) dG) (I (b5 (E (G Qh)) gV) a4)) (G (F QW))
lemma gY:V vV wi 8:=b8 (E (H Pt)) (G (H PG)) (I f1 (I (Z (H (G Qi)) dF) a4)) (H (F QW))
lemma hE:V xA wi 9:=b8 (H (G Pu)) (H (H PG)) (I gY (I (Z (F (G Qi)) fB) (I (b7 4093 fG) a4))) (F (F QW))
lemma hH:V Cv a3 5:=b8 (F (F Pv)) (F (H PG)) a4 (E (F QW))
lemma hI:V vV vU 8:=b8 (E (H Pt)) (E (H PG)) (I dG (I gV (I (b7 2047 hH) a4))) (G (E QW))
lemma hJ:V wU Ar 8:=Z (E (G Qi)) hI
lemma hQ:V xA Ar 9:=b8 (H (G Pu)) (G (F PG)) (I hJ a4) (H (E QW))
lemma hU:V Cy vu 8:=Z (G (H Qi)) gY
lemma hV:V CA vu 7:=Z (H (H Qi)) eT
lemma hW:V CB vu 9:=b8 (E (F Pv)) (H (F PG)) (I hU (I gu (I hV a4))) (F (E QW))
lemma hX:V zN vu 6:=Z (F (H Qi)) dl
lemma hY:V xN a3 5:=Z (E (H Qi)) fj
lemma hZ:V wW a3 6:=b8 (G (G Pu)) (F (F PG)) (I hY a4) (E (E QW))
lemma ia:V CF a3 6:=Z (G (F Qi)) hZ
lemma ib:V CG a3 5:=Z (H (F Qi)) fD
lemma ic:V CI a3 5:=Z (F (F Qi)) fD
lemma ie:V xA vu 9:=b8 (H (G Pu)) (E (F PG)) (b3 gv (b7 4091 fG) hX (b7 4091 ia) (b3 eh (b7 4091 ib) (b7 4091 ic) (b7 4091 hH) a4)) (G (G QX))
lemma ig:V xA xK 9:=Z (E (F Qi)) ie
lemma ii:V CM xL 8:=Z (G (E Qi)) ft
lemma ij:V zX wc 8:=Z (H (E Qi)) fo
lemma ik:V BE wc 8:=Z (F (E Qi)) eB
lemma il:V CO wc 8:=Z (E (E Qi)) dP
lemma ip:V AY vu 9:=b8 (H (G Pv)) (G (E PG)) (I hV (I (b7 4091 fG) (b3 (Z (G (G Qj)) dF) dt (Z (H (G Qj)) dV) (b7 4091 fE) a4))) (H (G QX))
lemma iq:V zP vu 6:=Z (F (G Qj)) dl
lemma it:V CU vu 11:=j8 (c7 b9 (G (H Qj)) (c0 (a9 (G (E Pv)) (H (E PG))) (I (b5 (H (H Qj)) gw) a4) (F (G QX))) (c7 cP (F (H Qj)) (c0 (a9 (G (E Pv)) (F (E PG))) (I (b5 (E (H Qj)) hE) a4) (E (G QX))) (c7 cV (G (F Qj)) (c0 (a9 (G (E Pv)) (H (E PG))) (I (b5 (H (F Qj)) gh) a4) (G (H QX))) (c7 cW (F (F Qj)) (c0 (a9 (G (E Pv)) (F (E PG))) (I (b5 (E (F Qj)) hQ) a4) (H (H QX))) (c7 cZ (G (E Qj)) (c0 (a9 (G (E Pv)) (E (E PG))) (b3 (b5 (H (E Qj)) hW) (b5 (F (H Qb)) ig) ii es a4) (F (H QX))) (c7 dg (F (E Qj)) (c0 (a9 (G (E Pv)) (G (G PH))) (b3 ij ik il ei a4) (E (H QX))) (c0 (a9 (G (E Pv)) (H (G PH))) (b3 gw hW ip ie (b3 hU gr iq (Z (E (G Qj)) dF) a4)) (G (F QX)))))))))
lemma iv:V C6 a3 7:=Z (G (G Qk)) fG
lemma iw:V C7 a3 6:=Z (H (G Qk)) gF
lemma ix:V C8 a3 8:=b8 (H (E Pv)) (F (G PH)) (b3 iv hZ ia iw a4) (H (F QX))
lemma iA:V Au Bi 8:=b8 (H (E Pu)) (F (E PF)) (I (b7 4089 fD) a4) (E (F QX))
lemma iD:V BQ xK 6:=Z (G (H Qk)) dF
lemma iI:V Ch vu 6:=Z (F (H Qk)) dF
lemma iJ:V Di a3 6:=Z (E (H Qk)) gF
lemma iK:V Dj a3 6:=Z (G (F Qk)) gF
lemma iO:V Ck Dm 9:=Z (E (F Qk)) (j8 (c7 b9 (G (H Qj)) (c0 (a9 (H (F Pv)) (G (G PG))) (I gL a4) (F (E QX))) (c7 cP (F (H Qj)) (c0 (a9 (H (F Pv)) (G (G PG))) (I iA a4) (E (E QX))) (c7 cW (F (F Qj)) (c0 (a9 (H (F Pv)) (H (G PG))) (I (Z (E (G Qk)) (b8 (H (E Pu)) (H (E PF)) (I (b5 (G (G Qh)) dN) a4) (G (E QX)))) a4) (O (O (G QY)))) (c7 cY (F (F Qk)) (c0 (a9 (H (F Pv)) (H (H PH))) (I (Z (H (H Qk)) (b8 (E (H Pv)) (G (H PH)) (I (b5 (F (H Qb)) iD) a4) (H (E QX)))) a4) (N (O (G QY)))) (c0 (a9 (H (F Pv)) (F (H PH))) (I iI (I (b7 4091 gP) (I (b7 4091 iJ) (b3 (b7 4091 iK) (b7 4091 fD) (b7 4091 (Z (H (F Qk)) fD)) (b7 4091 ic) a4)))) (N (G QY))))))))
lemma iQ:V xF a3 6:=b8 (F (G Pu)) (E (H PH)) (I fD a4) (O (O (H QY)))
lemma iR:V yY a3 6:=Z (H (E Qk)) iQ
lemma iS:V zJ a3 6:=Z (F (E Qk)) iQ
lemma iX:V Dt a3 6:=Z (F (G Ql)) gF
lemma iY:V Du a3 8:=b8 (G (G Pw)) (H (F PH)) (I iX (b3 iJ fE gT hH a4)) (N (H QY))
lemma iZ:V DE a3 8:=Z (E (G Ql)) iY
lemma jf:V DW DS 11:=b8 (F (G Pw)) (E (E PH)) (I (Z (H (F Ql)) dT) (I (Z (F (F Ql)) dT) (I (Z (E (F Ql)) dT) a4))) (H QZ)
lemma jg:V v7 vv 8:=b8 (G (F Pt)) (H (F PD)) (I (b5 (H (E Qd)) dw) a4) (F QZ)
lemma jj:V Bu Bp 8:=Z (F (E Ql)) dz
lemma jk:V xF ED 7:=b8 (F (G Pu)) (F (F PC)) (I (b5 (E (E Ql)) dF) a4) (E QZ)
lemma jm:V C4 EC 10:=b8 (E (G Pw)) (G (G PI)) (b3 (Z (G (E Ql)) jg) (Z (H (E Ql)) es) (b5 (H (G Qm)) jj) (Z (G (G Qm)) jk) a4) (G (G Q8))
lemma jp:V EI vu 5:=b8 (G (H Pw)) (H (G PI)) a4 (H (G Q8))
lemma ju:V EV wi 6:=Z (G (F Qm)) dF
lemma jv:V Du wi 9:=b8 (G (G Pw)) (G (H PI)) (I gY (I ju a4)) (G (H Q8))
lemma jw:V C4 Dm 9:=Z (H (F Qm)) ip
lemma jz:V zR vu 9:=b8 (F (F Pu)) (H (H PI)) (I gr (I (Z (F (F Qm)) eN) (I (Z (E (F Qm)) eN) a4))) (H (H Q8))
lemma jA:V EZ wi 9:=Z (G (E Qm)) jz
lemma jE:V zX CY 8:=Z (H (E Qm)) (b8 (G (F Pt)) (H (F PD)) (I (b5 (F (H Qe)) dw) a4) (G (F Q8)))
lemma jF:V AD vu 9:=j8 (c7 b9 (G (H Qj)) (c0 (a9 (F (E Pu)) (G (F PI))) (I (b8 (G (E Pu)) (F (H PI)) (I (b5 (E (E Qe)) dl) a4) (F (H Q8))) a4) (H (F Q8))) (c7 cP (F (H Qj)) (c0 (a9 (F (E Pu)) (G (F PI))) (I (b8 (G (E Pu)) (E (H PI)) (I (b7 4089 fj) a4) (E (H Q8))) a4) (F (F Q8))) (c7 cW (F (F Qj)) (c0 (a9 (F (E Pu)) (H (F PI))) (I jE a4) (E (F Q8))) (c7 cY (F (F Qk)) (c0 (a9 (F (E Pu)) (F (F PI))) (I fu a4) (G (E Q8))) (c0 (a9 (F (E Pu)) (E (F PI))) (I hX (I iI (b3 jp (b7 4091 ib) (b7 4091 fj) (b7 4091 hY) a4))) (H (E Q8)))))))
lemma jG:V Fw wi 9:=Z (F (E Qm)) jF
lemma jH:V xT a3 5:=Z (E (E Qm)) fD
lemma jI:V xU a3 6:=b8 (E (G Pu)) (G (E PI)) (I jH a4) (F (E Q8))
lemma jJ:V zH a3 6:=Z (G (G Qn)) jI
lemma jK:V Aw a3 6:=Z (H (G Qn)) gP
lemma jL:V AD a3 8:=b8 (F (E Pu)) (H (E PI)) (b3 fH jJ hZ jK a4) (E (E Q8))
lemma jN:V Fz a3 6:=Z (F (G Qn)) (b8 (G (G Pv)) (F (E PI)) (I fF a4) (G (G Q9)))
lemma jO:V FB a3 6:=Z (E (G Qn)) iQ
lemma jP:V FD a3 8:=b8 (E (H Pw)) (E (E PI)) (I fH (I jN (I jO a4))) (H (G Q9))
lemma jQ:V FI a3 9:=b8 (G (F Pw)) (G (G PJ)) (I jL (I jP a4)) (F (G Q9))
lemma jV:V FU a3 9:=b8 (E (F Pw)) (E (G PJ)) (I iZ (I (b8 (H (F Pw)) (H (G PJ)) (I (Z (G (H Qn)) jI) a4) (E (G Q9))) (I (b8 (F (F Pw)) (F (G PJ)) (I (Z (H (H Qn)) iQ) a4) (G (H Q9))) a4))) (H (H Q9))
lemma jX:V F1 Dm 8:=Z (F (H Qn)) (b8 (G (E Pw)) (G (H PJ)) (I eT a4) (F (H Q9)))
lemma jY:V F2 vy 7:=b8 (H (E Pw)) (H (H PJ)) (I dw a4) (E (H Q9))
lemma jZ:V F3 wi 7:=Z (E (H Qn)) jY
lemma j3:V F4 wi 8:=b8 (F (E Pw)) (F (H PJ)) (I jZ a4) (G (F Q9))
lemma j5:V Du vU 9:=b8 (G (G Pw)) (E (H PJ)) (I hI a4) (H (F Q9))
lemma kg:V y3 Dm 8:=b8 (H (F Pu)) (H (F PJ)) (I (b7 3071 iR) a4) (E (F Q9))
lemma kk:V Bn Dm 8:=Z (E (E Qn)) kg
lemma kl:V EB a3 7:=Z (G (G Qo)) fG
lemma km:V Gg a3 6:=Z (H (G Qo)) hZ
lemma kn:V Gh a3 8:=b8 (G (G Px)) (F (F PJ)) (I kl (I km (I iX a4))) (G (E Q9))
lemma ko:V Gl a3 6:=Z (F (G Qo)) iQ
lemma kr:V BC v6 8:=Z (E (H Qo)) dz
lemma ks:V zR v6 9:=b8 (F (F Pu)) (H (G PK)) (I kr a4) (E (G Ra))
lemma ku:V wm uR 8:=b8 (F (F Pt)) (F (G PK)) (I (b5 (H (F Qo)) (Z (G (F Qo)) dq)) a4) (G (H Ra))
lemma kx:V uQ a3 6:=b8 (H (G Pt)) (E (G PK)) (I fj a4) (H (H Ra))
lemma ky:V BC a3 6:=Z (E (F Qo)) kx
lemma kz:V zR a3 8:=b8 (F (F Pu)) (G (H PK)) (b3 ky jJ iS ko a4) (F (H Ra))
lemma kF:V FI vy 10:=b8 (G (F Pw)) (G (F PK)) (I fI a4) (H (E Ra))
lemma kG:V EZ vy 9:=Z (G (H Qp)) fm
lemma kH:V At xP 8:=b8 (G (E Pu)) (H (F PK)) (I (b5 (F (F Qb)) dl) (I (b5 (F (F Qb)) ew) a4)) (F (E Ra))
lemma kL:V F2 GF 8:=b8 (H (E Pw)) (F (F PK)) (I (b5 (F (H Qp)) dw) a4) (H (G Rb))
lemma kM:V GG a3 5:=Z (E (H Qp)) fj
lemma kN:V GH a3 5:=Z (G (F Qp)) fj
lemma kO:V FD vy 9:=j8 (c7 cZ (G (H Qd)) (c0 (a9 (E (H Pw)) (E (F PK))) (I (b8 (H (E Pw)) (F (F PK)) (I (b5 (H (H Qe)) dw) a4) (E (E Ra))) a4) (F (G Rb))) (c7 dg (H (H Qd)) (c0 (a9 (E (H Pw)) (E (F PK))) (I (b8 (H (E Pw)) (F (F PK)) (I (b5 (F (H Qe)) dw) a4) (G (G Rb))) a4) (E (G Rb))) (c7 dh (H (F Qp)) (c0 (a9 (E (H Pw)) (E (F PK))) (I kL a4) (G (H Rb))) (c7 b9 (E (H Qd)) (c0 (a9 (E (H Pw)) (G (E PK))) (I fp a4) (H (H Rb))) (c0 (a9 (E (H Pw)) (H (E PK))) (I dw (I ez (I (b7 4031 jN) (b3 (b7 4031 ib) (b7 4031 fk) (b7 4031 kM) (b7 4031 kN) a4)))) (F (H Rb)))))))
lemma kP:V BC Cd 8:=Z (F (F Qp)) fX
lemma kT:V wm Ar 7:=b8 (F (F Pt)) (F (E PK)) (I gl a4) (G (F Rb))
lemma kV:V GN Ar 5:=Z (E (E Qp)) dV
lemma kW:V GO Ar 5:=Z (G (G Qq)) dV
lemma kX:V zR Ar 9:=j8 (c7 b9 (H (G Qq)) (c0 (a9 (F (F Pu)) (H (G PK))) (I kP a4) (H (F Rb))) (c7 cU (F (G Qq)) (c0 (a9 (F (F Pu)) (E (E PK))) (I (Z (G (E Qp)) (b8 (F (F Pt)) (E (F PB)) (I (b5 (E (F Qp)) gl) a4) (E (H Rb)))) a4) (F (F Rb))) (c7 cV (E (G Qq)) (c0 (a9 (F (F Pu)) (H (G PK))) (I (Z (H (E Qp)) fX) a4) (E (F Rb))) (c7 cY (G (H Qq)) (c0 (a9 (F (F Pu)) (E (E PK))) (I dT a4) (G (E Rb))) (c0 (a9 (F (F Pu)) (G (G PL))) (b3 kT (Z (F (E Qp)) fZ) kV kW (b3 gl gx (b7 4079 gS) (b7 4079 gE) a4)) (H (E Rb)))))))
lemma kY:V GQ Ar 9:=Z (H (H Qq)) kX
lemma kZ:V GS vy 8:=b8 (E (G Px)) (H (G PL)) (I eP a4) (F (E Rb))
lemma lc:V GV vy 8:=Z (F (H Qq)) (b8 (F (E Pw)) (F (G PL)) (I eU a4) (E (E Rb)))
lemma ln:V Hb uM 5:=Z (E (F Qq)) dq
lemma lp:V Hc uM 9:=j8 (c7 cP (G (E Qh)) (c0 (a9 (F (H Px)) (H (H PL))) (I (b8 (H (E Pw)) (F (F PK)) (I (b5 (F (E Qe)) dl) a4) (F (G Rc))) a4) (H (H Rc))) (c7 cU (H (E Qh)) (c0 (a9 (F (H Px)) (H (H PL))) (I (b8 (H (E Pw)) (F (F PK)) (I (b5 (E (E Qe)) dl) a4) (E (G Rc))) a4) (F (H Rc))) (c7 cX (G (E Qq)) (c0 (a9 (F (H Px)) (F (H PL))) (I (Z (H (F Qq)) kL) a4) (E (H Rc))) (c7 cY (E (E Qh)) (c0 (a9 (F (H Px)) (H (H PL))) (I (b8 (H (E Pw)) (F (F PK)) (I (b5 (F (F Qb)) dl) a4) (G (H Rc))) a4) (G (F Rc))) (c0 (a9 (F (H Px)) (E (H PL))) (I dl (I (Z (F (F Qq)) dq) (I ln a4))) (H (F Rc)))))))
lemma lu:V Hh a3 8:=Z (E (E Qq)) jP
lemma lv:V Hi vy 12:=j8 (c7 cZ (G (H Qd)) (c0 (a9 (E (H Px)) (G (F PL))) (I (b5 (H (H Qe)) kF) a4) (F (F Rc))) (c7 dg (H (H Qd)) (c0 (a9 (E (H Px)) (G (F PL))) (I (b5 (F (H Qe)) kF) a4) (E (F Rc))) (c7 dh (H (F Qp)) (c0 (a9 (E (H Px)) (G (F PL))) (I (b5 (F (H Qp)) kF) a4) (G (E Rc))) (c7 di (F (H Qd)) (c0 (a9 (E (H Px)) (G (F PL))) (I (b5 (E (H Qe)) kF) a4) (H (E Rc))) (c7 b9 (E (H Qd)) (c0 (a9 (E (H Px)) (H (F PL))) (I (b5 (H (E Qb)) kG) (b3 ex kH (Z (H (H Qp)) fb) fc a4)) (F (E Rc))) (c7 cW (H (F Qe)) (c0 (a9 (E (H Px)) (F (F PL))) (b3 (b5 (G (H Qa)) kG) (b5 (G (H Qa)) kO) (b5 (G (G Qe)) kY) ek a4) (E (E Rc))) (c0 (a9 (E (H Px)) (E (F PL))) (I (b8 (H (H Px)) (G (H PL)) (b3 fI kZ lc (Z (E (H Qq)) (b8 (G (H Px)) (E (G PL)) (I eT a4) (G (G Rc)))) a4) (H (G Rc))) (b3 kG (Z (G (F Qq)) fm) kO (Z (H (E Qq)) lp) (b3 (Z (F (E Qq)) lp) kZ lc (b7 4031 lu) a4))) (G (G Rd)))))))))
lemma lw:V Hs uM 10:=b8 (G (F Px)) (G (E PL)) (I lp a4) (H (G Rd))
lemma lx:V Hv wi 9:=Z (G (G Qr)) jz
lemma lz:V Hv vy 9:=Z (H (G Qr)) fm
lemma lA:V Hs vy 10:=b8 (G (F Px)) (F (E PL)) (I lz (I kO a4)) (E (G Rd))
lemma lD:V Hz vu 9:=b8 (H (F Px)) (E (E PL)) (b3 gr (Z (F (G Qr)) jY) iq (Z (E (G Qr)) dl) a4) (G (H Rd))
lemma lE:V HE vu 9:=Z (G (H Qr)) lD
lemma lG:V Hv v6 9:=Z (H (H Qr)) ks
lemma lI:V Hv a3 8:=Z (E (H Qr)) kz
lemma lJ:V HI vu 8:=b8 (F (F Px)) (H (G PM)) (I (b7 4091 fG) a4) (F (H Rd))
lemma lL:V HK a3 7:=Z (H (F Qr)) fG
lemma lM:V Hz a3 7:=b8 (H (F Px)) (F (G PM)) (I ky a4) (E (H Rd))
lemma lN:V HE a3 7:=Z (F (F Qr)) lM
lemma lO:V F2 xK 6:=b8 (H (E Pw)) (E (G PM)) (I (b7 3967 fj) a4) (G (F Rd))
lemma lP:V HM xK 6:=Z (E (F Qr)) lO
lemma lQ:V wE uM 6:=b8 (F (E Pt)) (G (H PM)) (I dq a4) (H (F Rd))
lemma lR:V HN xK 6:=Z (G (E Qr)) lQ
lemma lT:V Hv Ar 9:=Z (H (H Qs)) kX
lemma lV:V Hz v6 9:=b8 (H (F Px)) (F (H PM)) (I kr a4) (F (G Re))
lemma lW:V HE v6 9:=Z (F (H Qs)) lV
lemma ma:V HU a3 5:=Z (H (F Qs)) fD
lemma mb:V HV a3 5:=Z (F (F Qs)) fD
lemma md:V Hs a3 10:=j8 (c7 b9 (E (F Qs)) (t5 [] lw) (c7 cP (G (E Qs)) (t5 [b9] (b8 (G (F Px)) (H (E PL)) (I lx a4) (F (G Rd)))) (c7 cY (H (E Qs)) (t5 [cP,b9] lA) (c7 cU (F (E Qs)) (t5 [cY,cP,b9] (b8 (G (F Px)) (G (G PM)) (I lE a4) (H (H Rd)))) (c7 cZ (E (E Qs)) (t5 [cU,cY,cP,b9] (j8 (c7 cY (H (E Qr)) (c0 (a9 (G (F Px)) (H (E PL))) (I (b5 (H (H Qe)) lz) a4) (F (F Rd))) (c7 dg (F (E Qr)) (c0 (a9 (G (F Px)) (H (E PL))) (I (b5 (E (E Qr)) lG) a4) (E (F Rd))) (c7 dh (G (G Qs)) (c0 (a9 (G (F Px)) (H (E PL))) (I (b5 (H (G Qs)) (Z (F (H Qr)) fm)) a4) (G (E Rd))) (c7 b9 (F (G Qs)) (c0 (a9 (G (F Px)) (G (E PL))) (I (b5 (H (G PZ)) lp) a4) (H (E Rd))) (c7 cP (E (G Qs)) (c0 (a9 (G (F Px)) (H (E PL))) (I (b5 (E (H Qa)) lx) a4) (F (E Rd))) (c7 cU (G (H Qs)) (c0 (a9 (G (F Px)) (G (G PM))) (I (b5 (H (E Qj)) lE) a4) (E (E Rd))) (c0 (a9 (G (F Px)) (H (H PM))) (I (b7 3967 lI) (I (Z (G (F Qr)) lJ) (I (b7 3967 fH) (b3 (b7 3967 lL) (b7 3967 lN) lP lR a4)))) (G (G Re))))))))))) (c7 cW (G (G Qt)) (t5 [cZ,cU,cY,cP,b9] (b8 (G (F Px)) (H (E PL)) (I lT a4) (H (G Re)))) (c7 dg (H (G Qt)) (t5 [cW,cZ,cU,cY,cP,b9] (b8 (G (F Px)) (E (H PM)) (I lG (I lW a4)) (E (G Re)))) (c7 cX (F (G Qt)) (t5 [dg,cW,cZ,cU,cY,cP,b9] (Z (E (H Qs)) lw)) (c7 dh (E (G Qt)) (t5 [cX,dg,cW,cZ,cU,cY,cP,b9] (Z (G (F Qs)) lA)) (c0 (a9 (G (F Px)) (G (F PM))) (I jP (b3 lu lI fH lL (b3 jH ib ma mb (b3 fj fk kM kN a4)))) (G (H Re))))))))))))
lemma mg:V GB v6 7:=Z (G (H Qt)) (b8 (E (G Pu)) (E (E PC)) (I dm a4) (F (H Re)))
lemma mh:V CG v6 6:=Z (H (H Qt)) dF
lemma mi:V Ia v6 7:=b8 (E (F Px)) (F (F PM)) (I mh a4) (E (H Re))
lemma ml:V FD v6 9:=b8 (E (H Pw)) (E (F PM)) (I mg (b3 mi (Z (F (H Qt)) eT) (Z (E (H Qt)) fP) (b7 3839 fH) a4)) (G (F Re))
lemma ms:V Hg uM 9:=Z (H (F Qt)) lp
lemma mt:V Ii uM 10:=b8 (H (E Px)) (E (E PM)) (I ms a4) (G (E Re))
lemma mw:V GY vu 10:=b8 (H (H Px)) (F (G PN)) (I jF a4) (E (E Re))
lemma mz:V Ip a3 8:=Z (E (F Qt)) jL
lemma mA:V EZ a3 8:=Z (G (E Qt)) kz
lemma mB:V GQ a3 8:=Z (H (E Qt)) kz
lemma mC:V Hc a3 7:=b8 (F (H Px)) (G (H PN)) (I fj a4) (H (G Rf))
lemma mE:V Ir a3 7:=b8 (F (E Px)) (H (H PN)) (I jO a4) (F (G Rf))
lemma mG:V Iv a3 6:=Z (G (G Qu)) jI
lemma mH:V Iw a3 6:=Z (H (G Qu)) hZ
lemma mI:V Hi a3 11:=j8 (c7 cY (H (E Qs)) (t5w [] (by decide) lv) (c7 cZ (E (E Qs)) (t5 [cY] (b8 (E (H Px)) (H (F PM)) (I (b7 3967 md) a4) (H (H Re)))) (c7 dg (H (G Qt)) (t5 [cZ,cY] (b8 (E (H Px)) (F (E PM)) (I (b8 (G (F Pw)) (G (E PM)) (I ml a4) (H (F Re))) (I (b8 (G (E Px)) (H (E PM)) (I lG a4) (F (F Re))) a4)) (E (F Re)))) (c7 dh (E (G Qt)) (t5w [dg,cZ,cY] (by decide) (Z (G (F Qt)) lv)) (c7 b9 (E (F Qs)) (t5 [dh,dg,cZ,cY] (b8 (E (H Px)) (G (G PN)) (I mt (I (b7 4094 md) a4)) (H (E Re)))) (c7 cP (G (E Qs)) (t5 [b9,dh,dg,cZ,cY] (b8 (E (H Px)) (H (G PN)) (I lx (I jA a4)) (F (E Re)))) (c7 cU (F (E Qs)) (t5 [cP,b9,dh,dg,cZ,cY] (b8 (E (H Px)) (E (G PN)) (I mw (I (Z (F (F Qt)) mw) a4)) (G (G Rf)))) (c0 (a9 (E (H Px)) (F (H PN))) (I md (I jL (I mz (b3 mA mB (Z (F (E Qt)) mC) mE (b3 (Z (E (E Qt)) mE) mG hZ mH a4))))) (E (G Rf))))))))))
lemma mN:V IE xK 6:=b8 (E (E Px)) (G (F PN)) (I (Z (G (H Qu)) dV) a4) (H (H Rf))
lemma mR:V IP xK 9:=Z (E (H Qu)) lp
lemma mS:V IQ vB 9:=b8 (H (G Py)) (F (F PN)) (I ed a4) (E (H Rf))
lemma mT:V vD HH 9:=Z (G (F Qu)) mS
lemma mV:V IU uM 9:=Z (F (F Qu)) lp
lemma mX:V uW a3 6:=Z (G (E Qu)) kx
lemma mY:V wJ a3 6:=Z (H (E Qu)) kx
lemma mZ:V IQ a3 8:=b8 (H (G Py)) (E (F PN)) (b3 mX mY iQ fD a4) (G (F Rf))
lemma nd:V vD a3 8:=Z (F (E Qu)) mZ
lemma nf:V IZ a3 8:=Z (E (E Qu)) mZ
lemma nh:V Ja a3 6:=Z (H (G Qv)) kx
lemma nq:V Jo a3 5:=Z (H (G Qw)) fD
lemma nr:V wz wi 9:=b8 (H (E Pt)) (H (G PO)) (I (Z (F (E Qv)) dF) (I (Z (E (E Qv)) dl) (I (Z (G (G Qw)) dq) (b3 dW (b7 4093 ma) (b7 4093 nq) (b7 4093 hH) a4)))) (G (G Rg))
lemma nB:V wv a3 6:=b8 (G (E Pt)) (F (G PO)) (I hH a4) (E (G Rg))
lemma nC:V wz xK 9:=j8 (c7 dg (F (E Qr)) (c0 (a9 (H (E Pt)) (E (G PO))) (I (Z (F (G Qw)) fV) a4) (G (H Rg))) (c7 dh (G (G Qs)) (c0 (a9 (H (E Pt)) (G (H PO))) (I (Z (E (G Qw)) (b8 (E (H Pt)) (H (G PC)) (I (b5 (H (H Qj)) eh) a4) (H (G Rg)))) a4) (H (H Rg))) (c7 dj (E (H Qw)) (c0 (a9 (H (E Pt)) (G (H PO))) (I (Z (H (H Qw)) (b8 (E (H Pt)) (H (G PC)) (I (b5 (G (H Qw)) eh) a4) (F (G Rg)))) a4) (F (H Rg))) (c7 cP (E (G Qs)) (c0 (a9 (H (E Pt)) (E (G PO))) (I (Z (F (H Qw)) dP) a4) (E (H Rg))) (c0 (a9 (H (E Pt)) (H (H PO))) (I (b7 3967 lL) (b3 (b7 3967 nB) (b7 3967 ma) (b7 3967 mb) (b7 3967 hH) a4)) (G (F Rg)))))))
lemma nI:V vA HH 8:=Z (E (F Qw)) fK
lemma nJ:V Ju HH 7:=Z (G (E Qw)) fd
lemma nQ:V wz a3 9:=j8 (c7 cP (G (E Qs)) (t5 [] nr) (c7 cZ (E (E Qs)) (t5 [cP] nC) (c7 cU (F (E Qs)) (t5 [cZ,cP] (Z (G (F Qw)) nr)) (c7 dg (H (G Qt)) (t5 [cU,cZ,cP] (b8 (H (E Pt)) (G (H PO)) (I (Z (H (F Qw)) gY) a4) (H (F Rg)))) (c7 cW (G (G Qt)) (t5 [dg,cU,cZ,cP] (b8 (H (E Pt)) (G (H PO)) (I (Z (F (F Qw)) hI) a4) (F (F Rg)))) (c7 dh (E (G Qt)) (t5 [cW,dg,cU,cZ,cP] (b8 (H (E Pt)) (F (H PO)) (I nI (I nJ a4)) (E (F Rg)))) (c7 cX (F (G Qt)) (t5 [dh,cW,dg,cU,cZ,cP] (b8 (H (E Pt)) (E (H PO)) (I dB a4) (G (E Rg)))) (c7 dj (H (G Qx)) (t5 [cX,dh,cW,dg,cU,cZ,cP] (Z (H (E Qw)) nC)) (c0 (a9 (H (E Pt)) (G (F PO))) (I lL (b3 (Z (F (E Qw)) fG) nB ma nq (b3 mb hH (Z (E (E Qw)) fj) (Z (G (G Qx)) fj) a4))) (H (E Rg)))))))))))
lemma nR:V JB xK 10:=b8 (E (G Py)) (H (F PO)) (I (b7 3967 nQ) a4) (F (E Rg))
lemma nZ:V Ip HH 9:=Z (E (H Qx)) fI
lemma n5:V Fw HH 9:=Z (G (F Qx)) fI
lemma oa:V yU xI 8:=b8 (G (F Pu)) (H (E PO)) (I (b5 (H (F Qx)) dG) (I (b5 (F (F Qx)) ju) a4)) (E (H Rh))
lemma oc:V JJ HH 8:=Z (G (E Qx)) fK
lemma od:V vV uM 7:=b8 (E (H Pt)) (F (E PO)) (I (b7 4094 fE) a4) (G (F Rh))
lemma oh:V JO HH 8:=Z (F (E Qx)) (b8 (G (H Py)) (E (E PO)) (I (Z (H (E Qx)) od) a4) (H (F Rh)))
lemma oj:V Bu xK 8:=Z (G (G Qy)) fK
lemma on:V BN xK 9:=b8 (F (H Pv)) (G (G PP)) (I oj (I (Z (H (G Qy)) eR) a4)) (F (F Rh))
lemma ov:V JB wi 10:=b8 (E (G Py)) (F (H PP)) (I jG (I (b7 4093 nQ) a4)) (F (G Ri))
lemma oy:V zX Cd 8:=Z (H (G Qz)) (b8 (G (F Pt)) (H (F PD)) (I (b5 (G (H Ql)) dw) a4) (E (G Ri)))
lemma oC:V J8 Ar 7:=Z (E (G Qz)) (b8 (E (H Pv)) (E (H PP)) (I iD a4) (H (H Ri)))
lemma oD:V CG Ar 6:=Z (G (H Qz)) dF
lemma oE:V AD Ar 9:=j8 (c7 b9 (H (G Qq)) (c0 (a9 (F (E Pu)) (H (F PI))) (I oy a4) (F (H Ri))) (c7 cP (H (H Qz)) (c0 (a9 (F (E Pu)) (H (F PI))) (I (Z (F (G Qz)) (b8 (G (F Pt)) (H (F PB)) (I (b5 (G (G Qh)) dN) a4) (G (H Ri)))) a4) (E (H Ri))) (c7 cU (F (G Qq)) (c0 (a9 (F (E Pu)) (H (F PI))) (I jE a4) (E (F Q8))) (c7 cY (G (H Qq)) (c0 (a9 (F (E Pu)) (G (F PP))) (I ek a4) (G (F Ri))) (c0 (a9 (F (E Pu)) (H (F PP))) (I oC (I gm (I oD (b3 kW gl (b7 4079 jH) (b7 4079 gR) a4)))) (H (F Ri)))))))
lemma oF:V Ip Ar 9:=Z (F (H Qz)) oE
lemma oL:V Fw a3 8:=Z (H (F Qz)) jL
lemma oN:V Ke vy 9:=b8 (H (H Py)) (F (E PP)) (I dz a4) (F (E Ri))
lemma oR:V wE vy 6:=b8 (F (E Pt)) (G (H PM)) (I dy a4) (G (G Rj))
lemma oT:V Kj uM 8:=b8 (F (H Py)) (G (G PQ)) (I (Z (G (E Qz)) oR) a4) (H (G Rj))
lemma oV:V F2 v6 6:=b8 (H (E Pw)) (E (G PM)) (I (b7 3839 fj) a4) (F (G Rj))
lemma pa:V F2 wi 6:=b8 (H (E Pw)) (E (G PM)) (I (b7 4093 fj) a4) (G (H Rj))
lemma pg:V Kw xK 10:=j8 (c7 cY (H (E Qr)) (c0 (a9 (G (F Py)) (F (G PQ))) (I (b5 (H (H Qe)) oN) a4) (H (H Rj))) (c7 dg (F (E Qr)) (c0 (a9 (G (F Py)) (E (G PQ))) (I (b8 (H (E Pw)) (E (E PP)) (I (b7 3711 fj) a4) (E (E Ri))) a4) (F (H Rj))) (c7 dh (G (G Qs)) (c0 (a9 (G (F Py)) (G (H PQ))) (I (b5 (H (G Qs)) (Z (F (F Qz)) oN)) a4) (E (H Rj))) (c7 b9 (F (G Qs)) (c0 (a9 (G (F Py)) (H (H PQ))) (I (b5 (H (G PZ)) lp) a4) (G (F Rj))) (c7 cU (G (H Qs)) (c0 (a9 (G (F Py)) (F (H PQ))) (I es a4) (H (F Rj))) (c7 cX (F (H QA)) (c0 (a9 (G (F Py)) (H (H PQ))) (I (b5 (E (H QA)) (Z (E (F Qz)) lp)) a4) (F (F Rj))) (c0 (a9 (G (F Py)) (E (H PQ))) (b3 (Z (H (E Qz)) oT) lO (b7 3967 kx) (Z (F (E Qz)) oV) (b3 (b8 (E (H Py)) (H (G PQ)) (I (Z (E (E Qz)) dV) a4) (E (G Rj))) (b7 3967 nh) lP (Z (G (G QA)) oV) (b3 lR (Z (H (G QA)) pa) (Z (F (G QA)) pa) mN (b3 (Z (E (G QA)) mN) er (Z (G (H QA)) dq) (Z (H (H QA)) dq) a4)))) (E (F Rj)))))))))
lemma pp:V Ip KF 10:=b8 (H (F Py)) (G (F PQ)) (b3 (Z (F (F QA)) ex) (Z (E (F QA)) fo) (Z (G (E QA)) kH) (Z (H (E QA)) fb) a4) (G (E Rj))
lemma pD:V KU uX 10:=b8 (F (F Py)) (F (F PQ)) (b3 (Z (E (G QB)) dr) (Z (G (H QB)) ku) (Z (H (H QB)) es) (Z (F (H QB)) jk) a4) (F (E Rj))
lemma pF:V K0 uX 11:=b8 (E (F Py)) (E (F PQ)) (I (Z (E (H QB)) pD) a4) (E (E Rj))
lemma pM:V KU xI 10:=b8 (F (F Py)) (G (E PQ)) (I (Z (H (F QB)) dn) (b3 (Z (F (F QB)) en) (Z (E (F QB)) ft) (Z (G (E QB)) ku) (Z (H (E QB)) du) a4)) (G (G Rk))
lemma pO:V K0 xI 11:=b8 (E (F Py)) (E (F PQ)) (I (Z (F (E QB)) pM) a4) (H (G Rk))
lemma pS:V vD vB 9:=Z (F (G QC)) mS
lemma pT:V IZ vB 9:=Z (E (G QC)) mS
lemma pU:V IU vB 9:=Z (G (H QC)) lp
lemma pV:V Bl xK 8:=Z (H (H QC)) fK
lemma pW:V K8 xK 9:=b8 (G (E Py)) (H (E PQ)) (I pV a4) (F (G Rk))
lemma pZ:V IP vB 9:=Z (G (F QC)) lp
lemma p8:V vp vy 6:=b8 (E (G Pt)) (F (E PQ)) (I dy a4) (E (G Rk))
lemma qb:V Je vB 11:=j8 (c7 b9 (G (G QD)) (c0 (a9 (F (G Py)) (E (E PQ))) (I (b5 (H (G QD)) pS) a4) (G (H Rk))) (c7 cP (F (G QD)) (c0 (a9 (F (G Py)) (E (E PQ))) (I (b5 (E (G QD)) pS) a4) (H (H Rk))) (c7 cU (G (H QD)) (c0 (a9 (F (G Py)) (E (E PQ))) (I (b5 (H (H QD)) pS) a4) (F (H Rk))) (c7 cV (F (H QD)) (c0 (a9 (F (G Py)) (G (G PS))) (I (b5 (E (H QD)) pT) a4) (E (H Rk))) (c7 cZ (G (F QD)) (c0 (a9 (F (G Py)) (H (G PS))) (I (b5 (E (H QA)) pS) (b3 (b5 (E (H QA)) pU) (b5 (H (F QD)) mR) (b5 (E (H QA)) (Z (F (H QC)) pW)) (Z (E (H QC)) du) a4)) (G (F Rk))) (c7 dj (F (F QD)) (c0 (a9 (F (G Py)) (F (G PS))) (I (b5 (E (F PZ)) pT) (b3 (b5 (E (F PZ)) pZ) dp ds dv a4)) (H (F Rk))) (c0 (a9 (F (G Py)) (E (G PS))) (I pU (b3 pZ (Z (H (F QC)) fK) (Z (F (F QC)) fK) (Z (E (F QC)) dl) (b3 (Z (G (E QC)) dl) (Z (H (E QC)) oR) (Z (F (E QC)) p8) (Z (E (E QC)) p8) a4))) (F (F Rk)))))))))
lemma qe:V xA v6 9:=Z (H (E QD)) hE
lemma qi:V Lu v6 7:=Z (G (G QE)) (b8 (G (G Pu)) (H (G PD)) (I ew a4) (E (F Rk)))
lemma qj:V Lw v6 7:=Z (H (G QE)) mi
lemma qm:V LD v6 9:=Z (E (G QE)) hW
lemma qn:V wU v6 8:=Z (G (H QE)) gY
lemma qo:V LF v6 11:=b8 (F (E Py)) (H (H PS)) (I ml (b3 qe (b8 (H (E Py)) (G (H PS)) (I fL (I (Z (F (E QD)) eN) (b3 (Z (E (E QD)) fz) qi qj (Z (F (G QE)) fB) a4))) (G (E Rk))) qm qn (b3 fL mg qi qj a4))) (H (E Rk))
lemma qy:V wY wc 8:=Z (E (F QE)) ex
lemma qB:V zZ uM 8:=Z (H (E QE)) fK
lemma qC:V LT uM 6:=Z (F (E QE)) dl
lemma rd:V Mj Ar 8:=b8 (G (H Pz)) (G (H PT)) (I gm a4) (E (H Rm))
lemma re:V Ml Ar 8:=Z (G (H QG)) rd
lemma rh:V Ii Ar 10:=b8 (H (E Px)) (H (H PT)) (I rd (b3 re (Z (H (H QG)) kT) (Z (F (H QG)) kT) gm a4)) (G (F Rm))
lemma ri:V Mp Ar 10:=Z (E (H QG)) rh
lemma rk:V CM a3 6:=Z (H (F QG)) jI
lemma rn:V LD wi 9:=Z (E (F QG)) hW
lemma rq:V CB Ar 9:=b8 (E (F Pv)) (H (F PT)) (I hJ a4) (G (E Rm))
lemma rv:V KY a3 8:=Z (H (E QG)) kz
lemma ry:V vV a3 6:=b8 (E (H Pt)) (E (F PT)) (I fE a4) (E (E Rm))
lemma rK:V wE Bh 8:=b8 (F (E Pt)) (E (E PB)) (I (b5 (E (E Qe)) dq) a4) (H (H Rn))
lemma rQ:V wE zC 8:=b8 (F (E Pt)) (E (E PB)) (I (b5 (G (F Qc)) er) a4) (E (H Rn))
lemma rV:V wm uM 6:=b8 (F (F Pt)) (F (G PU)) (I (Z (G (E QH)) dq) a4) (G (F Rn))
lemma rW:V MQ uM 6:=Z (H (E QH)) rV
lemma se:V BY a3 9:=b8 (G (F Pv)) (F (F PU)) (I kz (I (b8 (F (H Pv)) (H (F PU)) (I (Z (G (H QI)) kx) a4) (O (O (G Ro)))) a4)) (N (O (G Ro)))
lemma sg:V Lx a3 6:=Z (F (H QI)) gP
lemma sh:V Ck a3 8:=b8 (H (F Pv)) (E (F PU)) (b3 gP jK sg gQ (b3 iw iJ gG iK a4)) (N (G Ro))
lemma si:V MZ a3 8:=Z (E (H QI)) jP
lemma sk:V Lu a3 6:=Z (H (F QI)) hZ
lemma sl:V Lz a3 8:=b8 (H (E Py)) (G (E PU)) (b3 (Z (G (F QI)) jI) sk jN sg (b3 iQ ic nq kM a4)) (O (O (H Ro)))
lemma sn:V DP a3 8:=Z (F (F QI)) mZ
lemma so:V KU a3 8:=Z (E (F QI)) kz
lemma sp:V M2 a3 7:=b8 (E (H Pz)) (H (E PU)) (I mG (I jN a4)) (N (O (H Ro)))
lemma sr:V Na a3 11:=b8 (G (F Pz)) (F (E PU)) (b3 (Z (H (H QI)) se) sh oL si (b3 sl mZ sn mA (b3 mB so sp (Z (G (E QI)) sp) a4))) (N (H Ro))
lemma sw:V Nj a3 7:=b8 (H (F Pz)) (H (G PV)) (I (Z (F (E QI)) (b8 (H (H Pu)) (G (G PV)) (I (Z (H (E QI)) (b8 (E (F Pt)) (E (E PU)) a4 (O (O (F Ro))))) a4) (N (O (F Ro))))) a4) (N (F Ro))
lemma sB:V Nr a3 10:=b8 (E (F Pz)) (G (H PV)) (b3 (b8 (F (F Pz)) (F (G PV)) (I lI (I sw (I jI a4))) (G (E Ro))) mA (b8 (H (F Pu)) (E (G PV)) (I jI a4) (H (E Ro))) (Z (E (E QI)) mC) a4) (F (E Ro))
lemma sH:V wL uM 10:=Z (E (G QJ)) pg
lemma sJ:V wY a3 6:=Z (G (H QJ)) hZ
lemma sV:V wE GF 8:=b8 (F (E Pt)) (E (E PB)) (I (b5 (F (H Qp)) dy) a4) (G (G Rq))
lemma sY:V Hz vy 8:=b8 (H (F Px)) (F (G PW)) (I oR (I (b7 4031 ky) a4)) (H (G Rq))
lemma s7:V NT a3 7:=Z (G (E QJ)) lM
lemma s8:V NU a3 6:=Z (H (E QJ)) kx
lemma tc:V Oa vu 10:=b8 (G PA) (H (F PW)) (I gw (I lD a4)) (G (E Rq))
lemma te:V Og vu 9:=Z (G (G QK)) jz
lemma tg:V wL vu 10:=Z (F (G QK)) pg
lemma tn:V Om vu 8:=b8 (F PA) (E (F PW)) (I (Z (E (H QK)) eR) a4) (F (E Rq))
lemma tp:V Op wi 8:=b8 (O (E PA)) (G (E PW)) (I fd (I jZ a4)) (E (E Rq))
lemma tA:V NP xK 11:=b8 (F (E Pz)) (E (G PX)) (I (Z (H (G QL)) (b8 (F (F Pz)) (F (G PX)) (I lz (I (Z (G (G QL)) lp) a4)) (E (H Rr)))) a4) (G (F Rr))
lemma tD:V NP Bp 11:=b8 (F (E Pz)) (G (H PX)) (I (b8 (H PA) (F (F PW)) (I gh a4) (H (F Rr))) (I (Z (F (G QL)) mt) a4)) (F (F Rr))
lemma tO:V JR a3 6:=Z (G (F QL)) hZ
lemma tQ:V Oa vU 10:=b8 (G PA) (H (F PX)) (I (Z (F (H QL)) (b8 (O (E PA)) (G (F PX)) (I (b7 4079 jI) a4) (E (E Rr)))) (I gD (I gn (b3 (Z (E (H QL)) gm) (b7 2047 tO) gH (Z (H (F QL)) dR) a4)))) (O (O (G Rs)))
lemma uB:V Om a3 7:=b8 (F PA) (E (E PX)) (I sk a4) (N (E Rs))
abbrev RG:=l6 c9 g4 Pf EO
abbrev RH:List g7:=[⟨0,Nat.sub Pg (f7 RG),RG⟩]
set_option maxHeartbeats 0 in
lemma RI:RH.all (w7 c9 g4 Pd Pe zV 14)=true:=by decide +kernel
lemma RF:U c9 EO 14 EO:=x4 (a9 (N (E PA)) (O (H PY))) (b3 (b5 (H (H Qm)) jv) (b5 (G (F QN)) jw) (b5 (H (H Qm)) jA) (b5 (H (H Qm)) jG) (b3 (b7 3069 jQ) (b7 3069 jV) (b5 (G (F QN)) jX) (b5 (H (H Qm)) j3) a4)) RI
abbrev RL:=l6 c9 g4 Ph Dm
abbrev RM:List g7:=[⟨0,Nat.sub Pi (f7 RL),RL⟩]
abbrev RO:=RM.flatMap (fun s=>u9 c9 Pe KB 13 (true,s))
abbrev RP:=Fu c9 g4 Pd Pe KB 13
set_option maxHeartbeats 0 in
lemma RQ:(RO.take 3).all RP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma RR:((RO.drop 3).take 2).all RP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma RS:((RO.drop 5).take 9).all RP=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma RT:(RO.drop 14).all RP=true:=by decide +kernel
lemma RU:RO.all RP=true:=Xz RQ (y6 RR (y6 RS RT))
set_option maxHeartbeats 0 in
lemma RN:RM.all (w7 c9 g4 Pd Pe KB 14)=true:=Eg c9 g4 Pd Pe KB 11 RM (by decide +kernel) RU
lemma RK:U c9 Dm 14 Dm:=x4 (a9 (N (E PA)) (N (H PY))) (b3 (j8 (c7 cZ (E (G Qo)) (c0 (a9 (F (G Px)) (G (E PJ))) (I (b5 (E (F Qn)) (Z (H (F Qn)) j5)) a4) (F (E Q9))) (c7 dg (G (H Qo)) (c0 (a9 (F (G Px)) (H (E PJ))) (I (Z (G (E Qn)) (b8 (E (E Pw)) (G (F PJ)) (I (b5 (E (F Qn)) (Z (F (F Qn)) jp)) a4) (F (F Q9)))) a4) (E (E Q9))) (c7 dj (H (H Qo)) (c0 (a9 (F (G Px)) (F (E PJ))) (I (b5 (F (H Ql)) j5) a4) (G (G Ra))) (c7 b9 (F (H Qo)) (c0 (a9 (F (G Px)) (E (E PJ))) (I (Z (H (E Qn)) jg) a4) (H (G Ra))) (c0 (a9 (F (G Px)) (G (G PK))) (I (Z (F (E Qn)) kg) (I kk (I (b7 3071 iY) (b3 (b7 3071 iZ) (b7 3071 kn) (b7 3071 kl) (b7 3071 (b8 (H (G Px)) (E (F PJ)) (I gF (I ko a4)) (H (E Q9)))) a4)))) (F (G Ra)))))))) (Z (E (G Qp)) (j8 (c7 cY (E (E Qo)) (c0 (a9 (G (F Pv)) (H (H PK))) (I (b5 (E (H Qe)) fm) a4) (E (H Ra))) (c7 cZ (E (G Qo)) (c0 (a9 (G (F Pv)) (G (F PF))) (I (b5 (E (F Qn)) gf) a4) (G (F Ra))) (c7 dg (G (H Qo)) (c0 (a9 (G (F Pv)) (H (H PK))) (I (b5 (G (G Qp)) ks) a4) (H (F Ra))) (c7 dj (H (H Qo)) (c0 (a9 (G (F Pv)) (F (F PF))) (I gj a4) (E (F QV))) (c7 b9 (F (H Qo)) (c0 (a9 (G (F Pv)) (F (H PK))) (I (Z (F (F Qo)) ku) a4) (F (F Ra))) (c7 cU (H (G Qp)) (c0 (a9 (G (F Pv)) (H (H PK))) (I (b5 (F (G Qp)) jz) a4) (E (F Ra))) (c0 (a9 (G (F Pv)) (E (H PK))) (b3 kk (b7 3071 kz) (b7 3071 km) (b7 3071 gG) (b3 (b7 3071 iS) (Z (G (E Qo)) dq) (Z (H (E Qo)) dR) (Z (F (E Qo)) dR) a4)) (G (E Ra))))))))))) iO (b7 3071 mI) (b3 (b8 (F (E Pv)) (E (H PN)) (I jw (I (b7 3071 ix) (I (b7 3071 kn) a4))) (G (H Rf))) (Z (F (H Qu)) (b8 (G (G Py)) (H (F PN)) (I ip (b3 lJ (Z (F (G Qu)) eT) (Z (E (G Qu)) lQ) (Z (H (H Qu)) mN) a4)) (F (H Rf)))) (Z (H (E Qv)) (j8 (c7 cZ (G (H Qv)) (c0 (a9 (F (G Py)) (G (E PN))) (I (b5 (H (H Qv)) mR) a4) (H (F Rf))) (c7 dh (F (H Qv)) (c0 (a9 (F (G Py)) (H (E PN))) (I (b5 (E (H Qv)) mT) a4) (F (F Rf))) (c7 dj (G (F Qv)) (c0 (a9 (F (G Py)) (F (E PN))) (I (b5 (H (H Ql)) (Z (H (F Qu)) lp)) a4) (E (F Rf))) (c7 b9 (H (F Qv)) (c0 (a9 (F (G Py)) (F (E PN))) (I (b5 (F (F Qv)) mV) a4) (G (E Rf))) (c7 cP (E (F Qv)) (c0 (a9 (F (G Py)) (E (E PN))) (I (Z (E (F Qu)) dP) a4) (H (E Rf))) (c7 cU (G (E Qv)) (c0 (a9 (F (G Py)) (E (E PN))) (I il a4) (F (E Rf))) (c0 (a9 (F (G Py)) (G (G PO))) (I (b7 3839 nd) (I (b7 3839 nf) (I (b7 3839 (Z (G (G Qv)) fG)) (b3 (b7 3839 nh) (b7 3839 mX) (Z (F (G Qv)) lQ) (Z (E (G Qv)) lQ) a4)))) (E (E Rf))))))))))) (b7 3071 (j8 (c7 cZ (E (E Qs)) (t5 [] nR) (c7 dg (H (G Qt)) (t5 [cZ] (b8 (E (G Py)) (G (E PO)) (I (Z (F (H Qx)) (j8 (c7 cY (G (H Qx)) (c0 (a9 (F (E Pu)) (G (F PI))) (I (b8 (G (E Pu)) (F (H PI)) (I (b5 (F (H Qe)) dw) a4) (E (E Rg))) a4) (H (G Rh))) (c7 cZ (G (H Qv)) (c0 (a9 (F (E Pu)) (G (F PI))) (I (b8 (G (E Pu)) (E (H PI)) (I (b7 3711 fj) a4) (G (G Rh))) a4) (F (G Rh))) (c7 di (H (H Qx)) (c0 (a9 (F (E Pu)) (F (F PO))) (I (Z (F (G Qx)) iA) a4) (E (G Rh))) (c7 cU (G (E Qv)) (c0 (a9 (F (E Pu)) (H (F PI))) (I ij a4) (G (H Rh))) (c0 (a9 (F (E Pu)) (E (F PO))) (I (Z (E (G Qx)) dl) (b3 mh (b7 3839 jK) (b7 3839 jH) (b7 3839 gR) a4)) (H (H Rh))))))))) a4) (F (H Rh)))) (c7 dh (E (G Qt)) (t5w [dg,cZ] (by decide) (j8 (c7 cZ (H (H Qy)) (c0 (a9 (E (G Py)) (H (G PP))) (I (b5 (H (G Qs)) nZ) a4) (E (F Rh))) (c7 dg (F (H Qy)) (c0 (a9 (E (G Py)) (H (G PP))) (I (b5 (E (H Qv)) nZ) a4) (G (E Rh))) (c7 di (E (H Qy)) (c0 (a9 (E (G Py)) (H (G PP))) (I (b5 (G (F Qy)) nZ) a4) (H (E Rh))) (c7 dj (H (F Qy)) (c0 (a9 (E (G Py)) (F (G PP))) (I (b5 (F (F Qy)) n5) a4) (F (E Rh))) (c7 cP (E (F Qy)) (c0 (a9 (E (G Py)) (E (G PP))) (I (b5 (G (E Qy)) n5) (b3 (b7 3581 nQ) (Z (E (F Qx)) oa) (b5 (G (E Qy)) oc) (b5 (G (E Qy)) oh) a4)) (E (E Rh))) (c7 cU (H (E Qy)) (c0 (a9 (E (G Py)) (G (H PP))) (I (b5 (F (E Qy)) nZ) (b3 (b7 3579 nQ) (Z (E (E Qx)) oa) (b5 (F (E Qy)) oc) (b5 (F (E Qy)) oh) a4)) (G (G Ri))) (c0 (a9 (E (G Py)) (H (H PP))) (I nZ (b3 n5 (Z (F (G Qy)) on) (b7 3583 nQ) nI (b3 oh (Z (E (G Qy)) fd) nJ (Z (G (H Qy)) fd) a4))) (H (G Ri))))))))))) (c7 dj (H (G Qx)) (t5 [dh,dg,cZ] (Z (E (E Qy)) nR)) (c7 cP (G (E Qs)) (t5 [dj,dh,dg,cZ] ov) (c7 cU (F (E Qs)) (t5 [cP,dj,dh,dg,cZ] (Z (G (G Qz)) ov)) (c7 cW (G (G Qt)) (t5 [cU,cP,dj,dh,dg,cZ] (b8 (E (G Py)) (F (F PP)) (I oF (I (Z (E (H Qz)) oE) a4)) (F (F Ri)))) (c7 cX (F (G Qt)) (t5 [cW,cU,cP,dj,dh,dg,cZ] (b8 (E (G Py)) (G (E PP)) (I (Z (G (F Qz)) (b8 (F (H Pv)) (E (F PP)) (I jj a4) (E (F Ri)))) (I (b7 4063 nQ) a4)) (G (E Ri)))) (c0 (a9 (E (G Py)) (H (E PP))) (b3 nQ mz oL mH a4) (H (E Ri))))))))))))) (b3 (Z (G (F QA)) pg) (b7 3071 jV) (b7 3071 (Z (H (F QA)) jQ)) jX (b3 (b7 3071 jL) kg (b7 3071 kz) (b7 3071 ix) a4)))) RN
abbrev Sq:=l6 c9 g4 Pk Ar
abbrev Sr:List g7:=[⟨0,Nat.sub Pl (f7 Sq),Sq⟩]
set_option maxHeartbeats 0 in
lemma Ss:Sr.all (w7 c9 g4 Pd Pe zV 14)=true:=by decide +kernel
lemma So:U c9 Ar 14 Ar:=x4 (a9 (N (E PA)) (O (F PY))) (b3 rh ri oF lT (b3 kY hJ rd re a4)) Ss
abbrev Su:=l6 c9 g4 Pm Bp
abbrev Sv:List g7:=[⟨0,Nat.sub Pn (f7 Su),Su⟩]
abbrev Sx:=Sv.flatMap (fun s=>u9 c9 Pe zV 13 (true,s))
abbrev Sy:=Fu c9 g4 Pd Pe zV 13
set_option maxHeartbeats 0 in
lemma Sz:(Sx.take 1).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SA:((Sx.drop 1).take 3).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SB:((Sx.drop 4).take 1).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SC:((Sx.drop 5).take 2).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SD:((Sx.drop 7).take 3).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SE:((Sx.drop 10).take 2).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SF:((Sx.drop 12).take 2).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SG:((Sx.drop 14).take 7).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SH:((Sx.drop 21).take 2).all Sy=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SI:(Sx.drop 23).all Sy=true:=by decide +kernel
lemma SJ:Sx.all Sy=true:=Xz Sz (y6 SA (y6 SB (y6 SC (y6 SD (y6 SE (y6 SF (y6 SG (y6 SH SI))))))))
set_option maxHeartbeats 0 in
lemma Sw:Sv.all (w7 c9 g4 Pd Pe zV 14)=true:=Eg c9 g4 Pd Pe zV 11 Sv (by decide +kernel) SJ
lemma St:U c9 Bp 14 Bp:=x4 (a9 (N (E PA)) (N (F PY))) (b3 (Z (F (F QG)) (b8 (F (G Px)) (F (H PT)) (I (b7 4094 iY) (b3 od (Z (G (F QG)) dl) qC (b7 4094 rk) (b3 (b7 4094 km) (b7 4094 iX) (b7 4094 iJ) (b7 4094 ko) a4))) (H (F Rm)))) (b7 4087 (Z (G (H QH)) (j8 (c7 cP (G (E Qs)) (t5 [] (b8 (H (H Pz)) (E (H PT)) (I rn a4) (F (F Rm)))) (c7 cU (F (E Qs)) (t5 [cP] (b8 (H (H Pz)) (G (F PT)) (I (b7 4091 nQ) a4) (E (F Rm)))) (c7 cW (G (G Qt)) (t5 [cU,cP] (b8 (H (H Pz)) (E (H PT)) (I (Z (G (E QG)) rq) a4) (H (E Rm)))) (c7 cX (F (G Qt)) (t5 [cW,cU,cP] (b8 (H (H Pz)) (F (F PT)) (I pS a4) (F (E Rm)))) (c7 cZ (E (E Qs)) (t5 [cX,cW,cU,cP] (b8 (H (H Pz)) (G (E PT)) (I (b7 3967 nQ) (I (b7 3967 nd) (I (b7 3967 rv) (b3 (Z (F (E QG)) lJ) (b7 3967 ry) (b7 3967 jO) (Z (E (E QG)) dR) a4)))) (G (G Rn)))) (c7 dg (H (G Qt)) (t5 [cZ,cX,cW,cU,cP] (b8 (H (H Pz)) (H (E PT)) (I (Z (G (G QH)) ks) (I qm a4)) (H (G Rn)))) (c7 dh (E (G Qt)) (t5 [dg,cZ,cX,cW,cU,cP] (b8 (H (H Pz)) (F (E PT)) (I mT (I (Z (H (G QH)) fm) a4)) (F (G Rn)))) (c7 dj (H (G Qx)) (t5 [dh,dg,cZ,cX,cW,cU,cP] (b8 (H (H Pz)) (E (E PT)) (I (Z (F (G QH)) rq) (I (Z (E (G QH)) fm) a4)) (E (G Rn)))) (c0 (a9 (H (H Pz)) (G (G PU))) (b3 nQ nd rv ry a4) (G (H Rn)))))))))))))) (Z (F (G QI)) (j8 (c7 cU (H (E Qh)) (c0 (a9 (F (G Pw)) (E (G PU))) (I (Z (H (H QH)) rK) a4) (H (F Rn))) (c7 cV (E (E QH)) (c0 (a9 (F (G Pw)) (E (G PU))) (I (Z (F (H QH)) rK) a4) (F (F Rn))) (c7 cW (F (E Qh)) (c0 (a9 (F (G Pw)) (G (H PU))) (I (Z (G (F QH)) (b8 (F (H Pz)) (H (G PU)) (I (b5 (E (F Qp)) (Z (E (H QH)) gk)) a4) (F (H Rn)))) a4) (E (F Rn))) (c7 cX (G (E Qq)) (c0 (a9 (F (G Pw)) (H (H PU))) (I (Z (H (F QH)) rQ) a4) (G (E Rn))) (c7 cZ (G (G QI)) (c0 (a9 (F (G Pw)) (F (H PU))) (I ku a4) (H (E Rn))) (c7 dh (H (G QI)) (c0 (a9 (F (G Pw)) (E (H PU))) (I (Z (F (F QH)) ku) a4) (F (E Rn))) (c0 (a9 (F (G Pw)) (G (F PU))) (b3 (Z (E (F QH)) oT) rV rW (Z (F (E QH)) rV) a4) (E (E Rn))))))))))) (Z (E (G QI)) lp) (b3 gg jj (b7 4087 sr) (b7 4087 sB) a4)) Sw
abbrev SP:=l6 c9 g4 Po uM
abbrev SQ:List g7:=[⟨0,Nat.sub Pp (f7 SP),SP⟩]
set_option maxHeartbeats 0 in
lemma SR:SQ.all (w7 c9 g4 Pd Pe DN 14)=true:=by decide +kernel
lemma SN:U c9 uM 14 uM:=x4 (a9 (N (E PA)) (O (E PY))) (I sH (b3 gU lp ms mV (b3 fK qB (b7 4094 sB) (b7 4094 se) a4))) SR
abbrev SV:=l6 c9 g4 Pq a3
abbrev SW:List g7:=[⟨0,Nat.sub Ps (f7 SV),SV⟩]
abbrev SY:=SW.flatMap (fun s=>u9 c9 Pe Pr 13 (true,s))
abbrev SZ:=Fu c9 g4 Pd Pe Pr 13
set_option maxHeartbeats 0 in
lemma S0:(SY.take 2).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S1:((SY.drop 2).take 2).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S2:((SY.drop 4).take 2).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S3:((SY.drop 6).take 5).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S4:((SY.drop 11).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S5:((SY.drop 12).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S6:((SY.drop 13).take 3).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S7:((SY.drop 16).take 6).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S8:((SY.drop 22).take 2).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma S9:((SY.drop 24).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ta:((SY.drop 25).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tb:((SY.drop 26).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tc:((SY.drop 27).take 6).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Td:((SY.drop 33).take 7).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Te:((SY.drop 40).take 1).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:((SY.drop 41).take 7).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:((SY.drop 48).take 8).all SZ=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Th:(SY.drop 56).all SZ=true:=by decide +kernel
lemma Ti:SY.all SZ=true:=Xz S0 (y6 S1 (y6 S2 (y6 S3 (y6 S4 (y6 S5 (y6 S6 (y6 S7 (y6 S8 (y6 S9 (y6 Ta (y6 Tb (y6 Tc (y6 Td (y6 Te (y6 Tf (y6 Tg Th))))))))))))))))
set_option maxHeartbeats 0 in
lemma SX:SW.all (w7 c9 g4 Pd Pe Pr 14)=true:=Eg c9 g4 Pd Pe Pr 11 SW (by decide +kernel) Ti
lemma SS:U c9 a3 14 a3:=x4 (a9 (N (E PA)) (N (E PY))) (I (j8 (c7 cY (H (E Qs)) (t5 [] (b8 (F (H Pw)) (E (H PV)) (I fI a4) (H (G Rp)))) (c7 b9 (E (F Qs)) (t5 [cY] (b8 (F (H Pw)) (E (F PV)) (I (j8 (c7 cP (G (E Qh)) (c0 (a9 (H (G Pu)) (G (F PV))) (I fU a4) (F (G Rp))) (c7 cU (H (E Qh)) (c0 (a9 (H (G Pu)) (G (F PV))) (I fV a4) (E (G Rp))) (c7 cW (F (E Qh)) (c0 (a9 (H (G Pu)) (H (F PV))) (I oy a4) (G (H Rp))) (c7 cY (E (E Qh)) (c0 (a9 (H (G Pu)) (G (F PV))) (I fo a4) (H (H Rp))) (c0 (a9 (H (G Pu)) (F (F PV))) (I od (b3 dl dF (b7 4094 ia) (b7 4094 sJ) a4)) (F (H Rp)))))))) (I gU a4)) (E (H Rp)))) (c7 cZ (E (E Qs)) (t5 [b9,cY] (b8 (F (H Pw)) (G (E PV)) (I ig a4) (G (F Rp)))) (c7 cP (G (E Qs)) (t5 [cZ,b9,cY] (b8 (F (H Pw)) (H (E PV)) (I hE (I jv a4)) (H (F Rp)))) (c7 dg (H (G Qt)) (t5 [cP,cZ,b9,cY] (b8 (F (H Pw)) (G (E PV)) (I qe a4) (F (F Rp)))) (c7 cU (F (E Qs)) (t5 [dg,cP,cZ,b9,cY] (b8 (F (H Pw)) (F (E PV)) (I ie (I jF a4)) (E (F Rp)))) (c7 di (F (H QJ)) (t5 [cU,dg,cP,cZ,b9,cY] (b8 (F (H Pw)) (E (E PV)) (I iO a4) (G (E Rp)))) (c7 cW (G (G Qt)) (t5 [di,cU,dg,cP,cZ,b9,cY] (b8 (F (H Pw)) (F (E PV)) (I hQ (I oE a4)) (H (E Rp)))) (c0 (a9 (F (H Pw)) (G (G PW))) (b3 sh iY fG iv (b3 fH jJ gP (Z (H (H QJ)) gP) a4)) (F (E Rp)))))))))))) (I nQ (b3 mI sr (j8 (c7 b9 (E (F Qs)) (t5 [] (b8 (F (E Pz)) (H (G PW)) (I sH a4) (E (E Rp)))) (c7 cY (H (E Qs)) (t5 [b9] (b8 (F (E Pz)) (G (F PW)) (I (j8 (c7 cZ (G (H Qd)) (c0 (a9 (E (E Pz)) (G (H PW))) (I rQ a4) (G (H Rq))) (c7 dg (H (H Qd)) (c0 (a9 (E (E Pz)) (H (H PW))) (I (b5 (F (F Qc)) lV) a4) (H (H Rq))) (c7 dh (H (F Qp)) (c0 (a9 (E (E Pz)) (G (H PW))) (I sV a4) (F (H Rq))) (c7 cU (G (F Qe)) (c0 (a9 (E (E Pz)) (H (H PW))) (I (b5 (H (H PZ)) lD) a4) (E (H Rq))) (c7 cV (E (E QJ)) (c0 (a9 (E (E Pz)) (F (H PW))) (I (Z (E (H QJ)) ku) a4) (G (F Rq))) (c7 cW (H (F Qe)) (c0 (a9 (E (E Pz)) (F (H PW))) (I (Z (G (F QJ)) dT) a4) (H (F Rq))) (c0 (a9 (E (E Pz)) (E (H PW))) (b3 sY (Z (H (F QJ)) sY) (b8 (H (F Pz)) (E (G PW)) (I (Z (F (F QJ)) (b8 (F (F Pt)) (F (G PU)) (I fg a4) (F (G Rq)))) a4) (E (G Rq))) (Z (E (F QJ)) oT) (b3 (b7 4031 s7) (b7 4031 ky) (b7 4031 s8) (Z (F (E QJ)) lQ) a4)) (F (F Rq)))))))))) a4) (E (F Rq)))) (c7 cU (F (E Qs)) (t5w [cY,b9] (by decide) (j8 (c7 b9 (G (H Qj)) (c0 (a9 (F (E Pz)) (H (E PW))) (I (b5 (H (H Qj)) tc) a4) (G (G Rr))) (c7 cV (G (F Qj)) (c0 (a9 (F (E Pz)) (H (E PW))) (I (b5 (H (E QK)) tc) a4) (H (G Rr))) (c7 cW (F (F Qj)) (c0 (a9 (F (E Pz)) (H (E PW))) (I (b5 (G (H Qw)) tc) a4) (F (G Rr))) (c7 cX (F (E QK)) (c0 (a9 (F (E Pz)) (F (E PW))) (I (b5 (E (E QK)) (b8 (H PA) (F (F PW)) (I gw a4) (H (E Rq)))) a4) (E (G Rr))) (c7 cZ (G (E Qj)) (c0 (a9 (F (E Pz)) (E (E PW))) (b3 (b5 (H (E Qj)) lE) (b5 (H (E Qj)) te) (b5 (F (H Qb)) (Z (H (G QK)) lp)) ii a4) (G (H Rr))) (c7 dg (F (E Qj)) (c0 (a9 (F (E Pz)) (G (G PX))) (I (b5 (E (E Qa)) tg) (b3 (b5 (E (E Qa)) (Z (E (G QK)) pW)) qy ik (Z (G (H QK)) eB) a4)) (H (H Rr))) (c0 (a9 (F (E Pz)) (H (G PX))) (b3 tg gw (Z (H (H QK)) gw) lD (b3 (Z (F (H QK)) lD) te tn (Z (G (F QK)) tp) (b3 (Z (H (F QK)) tn) (Z (F (F QK)) j3) (Z (E (F QK)) tp) (Z (G (E QK)) oT) a4))) (F (H Rr))))))))))) (c7 cZ (E (E Qs)) (t5 [cU,cY,b9] tA) (c7 cV (H (F QM)) (t5 [cZ,cU,cY,b9] tD) (c7 dg (H (G Qt)) (t5 [cV,cZ,cU,cY,b9] (b8 (F (E Pz)) (G (F PW)) (I (b8 (E (E Pz)) (H (H PX)) (I lV (I lW a4)) (E (F Rr))) a4) (G (E Rr)))) (c7 cW (G (G Qt)) (t5 [dg,cV,cZ,cU,cY,b9] (b8 (F (E Pz)) (E (H PX)) (I (Z (E (G QL)) (b8 (F (F Pz)) (F (H PX)) (I lT a4) (H (E Rr)))) (I ri a4)) (F (E Rr)))) (c7 dh (E (G Qt)) (t5 [cW,dg,cV,cZ,cU,cY,b9] (Z (G (H QL)) tA)) (c7 cX (F (G Qt)) (t5 [dh,cW,dg,cV,cZ,cU,cY,b9] (Z (H (H QL)) tD)) (c7 dj (H (G Qx)) (t5 [cX,dh,cW,dg,cV,cZ,cU,cY,b9] (b8 (F (E Pz)) (F (F PX)) (I tQ (I (Z (F (F QL)) tQ) a4)) (N (O (G Rs))))) (c0 (a9 (F (E Pz)) (G PY)) (b3 (j8 (c7 b9 (E (F Qs)) (t5w [] (by decide) (j8 (c7 cU (H (E Qh)) (c0 (a9 (E (E Pz)) (H (H PW))) (I (b5 (H (H Qj)) lD) a4) (O (O (H Rs)))) (c7 cV (E (E QH)) (c0 (a9 (E (E Pz)) (G (H PW))) (I (Z (E (F QL)) rK) a4) (N (O (H Rs)))) (c7 cW (F (E Qh)) (c0 (a9 (E (E Pz)) (E (F PX))) (I kP a4) (N (H Rs))) (c7 cX (G (E Qq)) (c0 (a9 (E (E Pz)) (G (E PX))) (I (Z (G (E QL)) sV) a4) (O (O (F Rs)))) (c7 cZ (G (G QI)) (c0 (a9 (E (E Pz)) (F (H PW))) (I (Z (H (E QL)) ku) a4) (N (O (F Rs)))) (c7 dg (G (G QM)) (c0 (a9 (E (E Pz)) (H (H PW))) (I (b5 (F (G Qb)) lV) a4) (N (F Rs))) (c0 (a9 (E (E Pz)) (H (E PX))) (I (b8 (H (F Pz)) (E (G PW)) (I rW a4) (N (G Rs))) (I oT (I (Z (F (E QL)) lO) (b3 lQ (Z (E (E QL)) dq) ln (b7 4094 fk) a4)))) (O (O (E Rs)))))))))))) (c0 (a9 (E (E Pz)) (F (E PX))) (I lN (I s7 (I sw (b3 s8 (Z (H (G QM)) kx) fk fl a4)))) (N (O (E Rs)))))) (Z (F (G QM)) kz) (Z (E (G QM)) mC) uB (b3 (Z (G (H QM)) uB) (Z (H (H QM)) sw) (Z (F (H QM)) kx) ky (b3 rk s8 (Z (E (H QM)) jI) mY (b3 tO sJ sk (Z (G (F QM)) hZ) a4)))) Rt)))))))))))) jV (b3 jP jL kz sl (b3 ix iY iZ lI (b3 mB (Z (F (F QM)) kz) mZ si (b3 nf sn (Z (E (F QM)) mZ) (Z (G (E QM)) mZ) (b3 so kn fG iv a4)))))))) SX
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 Pd Pe 0 0 14 []=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:(u7 Pe 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I (i1 h9 i2 (H (E QM)) (b8 (H (H Pt)) (F (H PB)) (I (Z (G (E PZ)) dC) a4) (E (H QQ)))) (I (i1 h9 i2 (F (E QM)) (b8 (H (E Pt)) (F (E PB)) (b3 (Z (E (E PZ)) dL) (Z (F (G Qa)) dP) (Z (H (H Qa)) dT) (Z (G (F Qa)) (b8 (G (E Pt)) (H (E PB)) (I (b5 (E (H Qa)) dW) a4) (F (E QQ)))) a4) (E (E QQ)))) (I (i1 h9 i2 (E (E QM)) (Z (G (E Qa)) (b8 (E (E Pt)) (G (G PC)) (I (Z (H (F Qa)) ea) (I (Z (F (F Qa)) ea) (I (b5 (E (F PZ)) ed) a4))) (H (G QR))))) (I (i1 h9 i2 (G (G QN)) (b8 (H (G Pu)) (E (G PC)) (b3 dL (Z (H (E Qa)) dP) (Z (G (G Qb)) ei) (Z (H (G Qb)) ek) a4) (G (H QR)))) (I (i1 h9 i2 (H (G QN)) ev) (I (i1 h9 i2 (F (G QN)) eK) (I (i1 h9 i2 (E (G QN)) (j8 (c7 cY (G (E Qg)) (c0 (a9 (H (G Pw)) (F (F PH))) (I (b5 (G (H Ql)) fJ) a4) (O (O (F QY)))) (c7 cZ (H (E Qg)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (F (E Qg)) fT) a4) (N (O (F QY)))) (c7 dg (E (E Qg)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (H (H Ql)) gb) a4) (N (F QY))) (c7 di (H (G Qh)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (F (H Ql)) gb) a4) (O (O (E QY)))) (c7 b9 (F (G Qh)) (c0 (a9 (H (G Pw)) (G (E PH))) (I (b5 (E (G Qh)) gJ) (b3 (b5 (E (G Qh)) ga) (b5 (E (H Ql)) gU) gW ey a4)) (N (O (E QY)))) (c7 cU (G (H Qh)) (c0 (a9 (H (G Pw)) (H (E PH))) (I (b5 (H (H Qh)) it) a4) (N (E QY))) (c0 (a9 (H (G Pw)) (F (E PH))) (I (b8 (F (E Pv)) (E (G PH)) (b3 (Z (E (E Qj)) f2) gC (b7 2047 ix) (Z (F (G Qk)) eR) a4) (F (F QX))) (b3 (Z (G (G Ql)) (b8 (E (E Pv)) (G (F PH)) (I iO (b3 (Z (G (E Qk)) eT) (b7 3071 iR) (b7 3071 iS) (b7 3071 (Z (E (E Qk)) iQ)) a4)) (N (O (H QY))))) gJ (Z (H (G Ql)) eV) ga (b3 hI gB (b7 2047 ix) (b7 2047 iZ) a4))) (G QZ)))))))))) (I (i1 h9 i2 (G (H QN)) (Z (G (F Ql)) dC)) (I (i1 h9 i2 (H (H QN)) jf) (I (i1 h9 i2 (F (H QN)) jm) (I (i1 h9 i2 (E (H QN)) (b8 (F (H Pw)) (E (G PI)) (b3 (b5 (E (H Qm)) iO) (Z (F (G Qm)) dP) (Z (E (G Qm)) fy) (Z (F (H Qm)) (b8 (H (H Pw)) (F (G PI)) (I (b5 (H (H Qm)) (Z (G (H Qm)) jp)) a4) (F (G Q8)))) a4) (E (G Q8)))) (I RF (I (i1 h9 i2 (H (F QN)) (Z (G (F Qn)) ev)) (I RK (I (i1 h9 i2 (F (F QN)) pp) (I (i1 h9 i2 (E (F QN)) (b8 (H (E Pt)) (H (F PQ)) (b3 (Z (F (E QA)) gW) (Z (E (E QA)) dT) (b5 (F (G QB)) (Z (G (G QB)) dF)) (b5 (F (G QB)) (Z (H (G QB)) dF)) a4) (H (E Rj)))) (I (i1 h9 i2 (G (E QN)) (Z (G (F QB)) pF)) (I (i1 h9 i2 (H (E QN)) (Z (E (E QB)) pO)) (I (i1 h9 i2 (F (E QN)) (Z (G (G QC)) pM)) (I (i1 h9 i2 (E (E QN)) (Z (H (G QC)) dC)) (I (i1 h9 i2 (G (G QO)) (Z (E (F QD)) qb)) (I (i1 h9 i2 (H (G QO)) (Z (G (E QD)) dC)) (I (i1 h9 i2 (F (G QO)) (b5 (E (G QO)) qo)) (I (i1 h9 i2 (G (H QO)) (b8 (G (E Pv)) (F (H PS)) (I (Z (H (H QE)) jm) a4) (F (E Rk)))) (I (i1 h9 i2 (H (H QO)) (b5 (H (G Qa)) qo)) (I (i1 h9 i2 (F (H QO)) (b5 (E (H QO)) qo)) (I (i1 h9 i2 (G (F QO)) (b5 (F (G Qb)) qo)) (I (i1 h9 i2 (H (F QO)) qo) (I (i1 h9 i2 (F (F QO)) (Z (F (H QE)) dC)) (I (i1 h9 i2 (E (F QO)) (Z (E (H QE)) jf)) (I (i1 h9 i2 (G (E QO)) (Z (G (F QE)) (b8 (E (E Py)) (E (H PS)) (I eK a4) (E (E Rk))))) (I (i1 h9 i2 (H (E QO)) (Z (F (F QE)) (b8 (H (H Pt)) (F (H PB)) (I (Z (H (F QE)) ev) a4) (G (G Rl))))) (I (i1 h9 i2 (F (E QO)) (Z (G (E QE)) (b8 (H (G Pu)) (G (F PS)) (I qy (b3 ij dP ei (b5 (H (G Qa)) qn) a4)) (H (G Rl))))) (I (i1 h9 i2 (E (E QO)) (Z (E (E QE)) (b8 (E (G Pw)) (H (F PS)) (b3 (b5 (H (G PZ)) qB) (b5 (H (F Qo)) oj) (b5 (H (F Qo)) fN) (b5 (H (G PZ)) qC) a4) (F (G Rl))))) (I (i1 h9 i2 (O (G QP)) (j8 (c7 cY (H (E Qr)) (c0 (a9 (H (G Pw)) (F (F PH))) (I (b5 (H (H Qe)) fJ) a4) (E (E Rl))) (c7 dg (F (E Qr)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (H (H Qv)) fT) a4) (G (G Rm))) (c7 di (G (E QF)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (E (F Qn)) fT) a4) (H (G Rm))) (c7 dj (E (H Qw)) (c0 (a9 (H (G Pw)) (E (F PH))) (I (b5 (F (E Qg)) fT) a4) (F (G Rm))) (c7 b9 (F (G Qs)) (c0 (a9 (H (G Pw)) (G (G PT))) (b3 (b5 (H (F Qo)) (b8 (G (G Pz)) (F (F PS)) (I pV a4) (E (G Rl)))) (b5 (H (G PZ)) (b8 (E (F Pu)) (E (F PS)) (I qB a4) (G (H Rl)))) (Z (G (G QF)) jg) (b8 (E (G Pu)) (G (E PS)) (I (b5 (H (G PZ)) dm) a4) (H (H Rl))) a4) (E (G Rm))) (c0 (a9 (H (G Pw)) (H (G PT))) (b3 fS (Z (H (G QF)) fR) on ig (b3 (Z (G (F QF)) (j8 (c7 cP (H (H Qz)) (c0 (a9 (H (F Pw)) (H (E PS))) (I (Z (E (G QF)) (b8 (E (G Pu)) (E (G PD)) (I (b5 (F (G QF)) fa) a4) (F (H Rl)))) a4) (H (F Rl))) (c7 cU (F (G Qq)) (c0 (a9 (H (F Pw)) (H (E PS))) (I (Z (G (H QF)) (b8 (E (G Pu)) (G (E PS)) (I (b5 (F (E Qe)) dm) a4) (E (H Rl)))) a4) (F (F Rl))) (c7 cV (E (G Qq)) (c0 (a9 (H (F Pw)) (H (E PS))) (I (Z (F (H QF)) (b8 (E (G Pu)) (E (G PD)) (I (b5 (H (H QF)) fa) a4) (G (F Rl)))) a4) (E (F Rl))) (c7 cY (G (H Qq)) (c0 (a9 (H (F Pw)) (H (E PS))) (I fw a4) (G (E Rl))) (c0 (a9 (H (F Pw)) (F (E PS))) (b3 oC gy oD fx (b3 (Z (E (H QF)) dV) kV gx (b7 4079 gE) a4)) (H (E Rl))))))))) (Z (H (F QF)) hI) (b8 (H (G Pz)) (E (E PS)) (I (Z (F (F QF)) eM) a4) (F (E Rl))) (Z (E (F QF)) gA) a4)) (G (H Rm)))))))))) (I (i1 h9 i2 (N (G QP)) (Z (H (E QF)) pF)) (I (i1 h9 i2 (O (O (H QP))) (Z (F (E QF)) jf)) (I (i1 h9 i2 (N (O (H QP))) (Z (E (E QF)) pD)) (I (i1 h9 i2 (N (H QP)) (Z (G (G QG)) pM)) (I (i1 h9 i2 (O (O (F QP))) (Z (H (G QG)) pO)) (I (i1 h9 i2 (N (O (F QP))) (Z (F (G QG)) (b8 (F (G Pz)) (F (G PT)) (I pp a4) (H (H Rm))))) (I (i1 h9 i2 (N (F QP)) (b8 (E (G Pz)) (E (G PT)) (I fJ a4) (F (H Rm)))) (I (i1 h9 i2 (O (O (E QP))) (Z (E (G QG)) qb)) (I So (I St (I (i1 h9 i2 (N (O (E QP))) (b8 (G (E Pz)) (H (H PV)) (I it a4) (E (E Ro)))) (I (i1 h9 i2 (N (E QP)) (b8 (H (E Pz)) (F (H PV)) (I hE (I rn (b3 lx (Z (G (G QJ)) lp) (b7 4093 nQ) (Z (H (G QJ)) fK) (b3 (Z (F (G QJ)) fK) (b7 4093 jP) (b7 4093 lu) (b7 4093 mZ) a4)))) (G (G Rp)))) (I SN (I SS a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(9580529057:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (9580529057:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124980__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,8]⟩,⟨.or,[1,11]⟩,⟨.or,[2,7]⟩,⟨.not,[12]⟩,⟨.or,[10,12]⟩,⟨.or,[2,13]⟩,⟨.or,[3,13]⟩,⟨.and,[5,9]⟩,⟨.or,[6,17]⟩,⟨.and,[16,20]⟩,⟨.and,[14,18]⟩,⟨.or,[21,22]⟩,⟨.or,[4,19]⟩,⟨.and,[15,24]⟩,⟨.or,[25,23]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124980__k15_aux
open PEqualNP.Outside.V_meta_124980__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124980__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
