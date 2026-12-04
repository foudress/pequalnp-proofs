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
namespace PEqualNP.Outside.V_meta_124969__k15_aux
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
def g4:ℕ:=19415170293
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
lemma cE:w8 (Fq.map (fun p=>(19415170293:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
abbrev a6:=63
abbrev a8:=4032
abbrev b3:=0x3f000
abbrev b8:=0xfc0000
abbrev b9:=0x3f000000
abbrev cP:=0xfc0000000
abbrev cU:=0x41041041
abbrev cV:=0x82082082
abbrev cW:=0x104104104
abbrev cX:=0x208208208
abbrev cY:=0x410410410
abbrev cZ:=0x820820820
abbrev dg:List (ℕ×ℕ):=[]
abbrev sE:=0x134c0013
abbrev sF:=B 4087
abbrev sG:=0x1080011
abbrev sH:=0x12440002
abbrev sI:=0xfffff
abbrev sJ:=B 3967
abbrev sK:=0x33cc0033
abbrev sL:=0x7ffffffff
abbrev sM:=[(sE,7)]
abbrev sN:=0x19640640
abbrev sO:=B 3583
abbrev sP:=0x1b6c06c0
abbrev sQ:=0x12804c0
abbrev sR:=0x1a440200
abbrev sS:=0xfffffffff
abbrev sT:=[(sN,7)]
abbrev sU:=0xcf3000033
abbrev sV:=0x2c02cb
abbrev sW:=0x2800c1
abbrev sX:=0x4020a
abbrev sY:=0x68069a
abbrev sZ:=B 3071
abbrev s3:=0x1a68069a
abbrev s4:=0x280490
abbrev s5:=0x1a40020a
abbrev s6:=[(sY,7)]
abbrev s7:=0xcb2c80032
abbrev s8:=0x1b6c001b
abbrev s9:=0x1280011
abbrev ta:=0x1a44000a
abbrev tb:=0x8e38c0023
abbrev tc:=0xd340340
abbrev td:=0x15540540
abbrev te:=0x1d740740
abbrev tf:=0x5300440
abbrev tg:=0x18440300
abbrev th:=[(tc,6),(td,6),(sN,6)]
abbrev ti:=0x4d34c0013
abbrev tj:=0xcf3cc0033
abbrev tk:=0x481080031
abbrev tm:=0x872c40002
abbrev tn:=0x7fffffffffffffff
abbrev tp:=[(sK,8),(sU,8),(s7,8),(tb,8),(ti,8)]
abbrev tq:=0x1084210
abbrev tr:=0x118c631
abbrev ts:=B 4031
abbrev tu:=0x34034d
abbrev tv:=0x3c03cf
abbrev tw:=0x3800c5
abbrev tx:=0x4030a
abbrev ty:=[(sV,7),(tu,7)]
abbrev tz:=0x596580016
abbrev tA:=B 4063
abbrev tB:=0x6c06db
abbrev tC:=0x2804d1
abbrev tD:=0x44020a
abbrev tE:=[(sV,7)]
abbrev tF:=0x5d7000017
abbrev tG:=0x5d75c0000
abbrev tH:=0x5d75c0017
abbrev tI:=0x485180015
abbrev tJ:=0x152440002
abbrev tK:=[(tz,9),(tF,8),(ti,8),(tG,8)]
abbrev tL:=0x84210
abbrev tM:=0x8c630
abbrev tN:=0xb2c02cb
abbrev tO:=0x12800c1
abbrev tP:=0xa04020a
abbrev tQ:=0x134c04d3
abbrev tR:=0x10804d1
abbrev tS:=0x19640019
abbrev tT:=0x19640659
abbrev tU:=[(tS,7)]
abbrev tV:=0xb2c02c0
abbrev tW:=[(tV,7)]
abbrev tX:=0x1b6c06db
abbrev tY:=0x12804d1
abbrev tZ:=0x1a44020a
abbrev t4:=0xffffffffffffffff
abbrev t6:=[(tN,8),(tQ,8),(tT,8),(s3,8),(sP,8),(tB,8)]
abbrev t7:=0x21084210
abbrev uA:=0x2318c631
abbrev uB:=0x9e79c0027
abbrev uC:=0x16580596
abbrev uD:=B 4093
abbrev uE:=0x1e780780
abbrev uF:=0x1e78079e
abbrev uG:=0x4380494
abbrev uH:=0x1a40030a
abbrev uI:=[(uC,9),(uE,8)]
abbrev uJ:=0xdb6d80036
abbrev uK:=0x5c05c0017
abbrev uL:=0x279c0027
abbrev uM:=0x9c09c0027
abbrev uN:=0xdf7dc0037
abbrev uO:=0x485180035
abbrev uQ:=0x972c40002
abbrev uR:=0xfffffffffffffffffffffffff
abbrev uS:=[(tj,10),(tH,10),(uB,10),(uJ,10),(uK,9),(uL,8),(uM,8),(sU,8)]
abbrev uT:=0x8421084210
abbrev uU:=0xffffc003f
abbrev uV:=0x485380035
abbrev uW:=0xb7ac4000a
abbrev uX:=0x7fffffffffffffffffffffffffffffffffff
abbrev uY:=[(uN,12)]
abbrev uZ:=[(tH,10),(uJ,10)]
abbrev vm:=B 3839
abbrev vn:=B 3837
abbrev vo:=[(td,7)]
abbrev vp:=0x555540540
abbrev vq:=B 3055
abbrev vr:=B 3567
abbrev vs:=0x659640000
abbrev vt:=0x258440000
abbrev vu:=0x3ffff
abbrev vv:=0x659640019
abbrev vw:=0x401200011
abbrev vx:=0x258440008
abbrev vy:=[(vs,6)]
abbrev vz:=0x659640640
abbrev vA:=0x640640019
abbrev vB:=[(tS,7),(vA,7)]
abbrev vC:=0x75d740000
abbrev vD:=0x75d740740
abbrev vE:=0x358440300
abbrev vF:=[(vp,9),(te,9),(vz,9),(vC,9)]
abbrev vG:=0x8c631
abbrev vH:=0xf7df40f40
abbrev vI:=0x405300c40
abbrev vJ:=0xb78c40300
abbrev vK:=0xffffffffffffffffffffffff
abbrev vL:=[(vD,11)]
abbrev vM:=0xefbec003b
abbrev vN:=B 3999
abbrev vO:=B 4023
abbrev vQ:=[(tV,7),(sN,7)]
abbrev vR:=0x2cb00b2c
abbrev vS:=B 2039
abbrev vT:=0xa80a80aaa
abbrev vU:=B 3581
abbrev vV:=0x2eb80b80
abbrev vW:=0xb80b8002e
abbrev vX:=0xbaeb80bae
abbrev vY:=0x843808a4
abbrev vZ:=0xb2a80030a
abbrev v4:=0x7ffffffffffffffffffffffff
abbrev v5:=[(vR,9),(vT,9),(vV,9),(vW,9)]
abbrev v6:=0x94a52
abbrev v7:=0xfbef8003e
abbrev wc:=B 3807
abbrev wd:=0x6db6c0000
abbrev we:=B 4079
abbrev wf:=0x69a68001a
abbrev wg:=0x6db6c001b
abbrev wh:=0x481280011
abbrev wi:=0x25a44000a
abbrev wj:=[(ti,9),(vv,9),(wd,9),(wf,8)]
abbrev wk:=0x94631
abbrev wl:=B 3551
abbrev wm:=0x481280031
abbrev wn:=0xa7ac4000a
abbrev wo:=[(wg,11)]
abbrev wp:=B 3959
abbrev wq:=0x555540015
abbrev wr:=B 3039
abbrev wt:=0x1c700700
abbrev wu:=B 3069
abbrev wv:=[(td,7),(wt,7)]
abbrev ww:=B 4015
abbrev wx:=[(tc,7)]
abbrev wy:=58254
abbrev wz:=0x38038e
abbrev wA:=B 3838
abbrev wB:=[(wz,6)]
abbrev wC:=[(wq,9),(tG,9),(ti,9),(uK,9),(tz,9)]
abbrev wD:=[(tH,11)]
abbrev wE:=B 4086
abbrev wF:=0x2bac002b
abbrev wG:=B 4078
abbrev wH:=[(sE,6)]
abbrev wI:=B 2943
abbrev wJ:=0x2cb2c000b
abbrev wK:=B 4062
abbrev wL:=0xac0ac002b
abbrev wM:=B 4094
abbrev wN:=0x238c0023
abbrev wO:=0x29a40029
abbrev wP:=0xa69a40029
abbrev wQ:=0x1200021
abbrev wR:=0xa68840008
abbrev wS:=0xffffffff
abbrev wT:=[(wO,7)]
abbrev wU:=0xaaaa8002a
abbrev wV:=0x2c02c000b
abbrev wW:=0xaebac002b
abbrev wX:=0x81280021
abbrev wY:=0xa6a84000a
abbrev wZ:=0xfffffffffffffff
abbrev xA:=[(wF,9)]
abbrev xB:=[(wJ,9)]
abbrev xC:=B 3966
abbrev xD:=[(wL,8),(wN,7)]
abbrev xE:=[(wU,8),(wL,8),(wV,7),(wF,7),(wN,6),(wO,6)]
abbrev xF:=0x27394a31
abbrev xG:=B 4092
abbrev xH:=[(sV,6)]
abbrev xI:=B 4077
abbrev xJ:=0x2bac0aeb
abbrev xK:=0x1a680680
abbrev xL:=0x280480
abbrev xM:=0x1a400200
abbrev xN:=0x3ae80e80
abbrev xO:=B 2559
abbrev xP:=[(xK,5)]
abbrev xQ:=0x2cb0002cb
abbrev xR:=B 4047
abbrev xS:=0x2cb2c0000
abbrev xT:=[(xS,7)]
abbrev xU:=0x2cb2c02c0
abbrev xV:=0xaebac0ac0
abbrev xW:=0x812808c0
abbrev xX:=0xa6a840200
abbrev xY:=[(xU,8)]
abbrev xZ:=[(tV,6)]
abbrev x3:=[(sY,6)]
abbrev yA:=[(sP,7),(tQ,7),(tB,7),(s8,7),(s3,7),(sV,6),(tV,6),(sE,6),(tS,6)]
abbrev yB:=0x108421084210
abbrev yC:=0x8e30008e3
abbrev yD:=0xaeb000aeb
abbrev yE:=0x810008e1
abbrev yF:=0xa6a00020a
abbrev yG:=[(yC,7)]
abbrev yH:=0x2aa80aaa
abbrev yI:=0xaaaa80aaa
abbrev yJ:=0x802808a0
abbrev yK:=0xa2a80020a
abbrev yL:=0x3fffffffffffff
abbrev yM:=[(vT,7),(yH,7)]
abbrev yN:=0x238c08e3
abbrev yO:=0xaebac0aeb
abbrev yP:=0x812808e1
abbrev yQ:=0xa6a84020a
abbrev yR:=[(wW,10)]
abbrev yS:=[(tN,9)]
abbrev yT:=B 4071
abbrev yU:=[(xJ,10)]
abbrev yV:=[(xQ,9)]
abbrev yW:=B 3951
abbrev yX:=[(wW,9),(xV,9),(xJ,9),(xS,7),(yD,8),(yI,8),(yN,7),(yC,7)]
abbrev yY:=0xbefbc002f
abbrev yZ:=B 2047
abbrev y3:=0xe80e8003a
abbrev y4:=B 2015
abbrev y5:=0xf3cf0003c
abbrev zA:=0xbae00002e
abbrev zB:=0xdb6d80000
abbrev zC:=0xd80d80036
abbrev zD:=B 1887
abbrev zE:=B 2014
abbrev zF:=[(uN,11)]
abbrev zG:=B 2007
abbrev zH:=B 1999
abbrev zI:=B 1951
abbrev zJ:=[(vM,12)]
abbrev zK:=B 1759
abbrev zL:=[(v7,12)]
abbrev zM:=B 1503
abbrev zN:=B 991
abbrev zO:=[(yY,11),(uJ,10),(y3,9),(y5,9),(vC,9),(zA,8),(zB,8),(zC,8)]
abbrev zP:=0xffffc0fc0
abbrev zQ:=0x1c01c7
abbrev zR:=[(sV,7),(tu,7),(zQ,6)]
abbrev zS:=0x175c05c0
abbrev zT:=0x1f7c07c0
abbrev zU:=0x53804c0
abbrev zV:=0x1a440300
abbrev zW:=0xffffffffffffff
abbrev zX:=[(zS,9),(uE,8),(te,8)]
abbrev zY:=0x9a69809a6
abbrev zZ:=[(zY,10)]
abbrev Ai:=0xbefbc0bc0
abbrev Aj:=0x2eb80bae
abbrev Ak:=0xb80b80bae
abbrev Al:=[(Aj,10),(Ak,10)]
abbrev Am:=0xdf7dc0dc0
abbrev An:=B 3519
abbrev Ao:=0xac0aeb
abbrev Ap:=B 1535
abbrev Aq:=0x2bac0ac0
abbrev Ar:=0x29a40a40
abbrev As:=0x2c02c02cb
abbrev At:=B 3455
abbrev Au:=[(Ao,9)]
abbrev Av:=B 3582
abbrev Aw:=[(Aq,9)]
abbrev Ax:=B 3575
abbrev Ay:=[(xV,9),(wO,7),(Ar,7),(yD,8),(As,7),(vT,7),(yH,7)]
abbrev Az:=0x421084210
abbrev AA:=0xfbef80f80
abbrev AB:=0x9e79c09c0
abbrev AC:=0x2db40b40
abbrev AD:=B 2031
abbrev AE:=[(yH,8)]
abbrev AF:=0xbefbc0000
abbrev AG:=0xbae000b80
abbrev AH:=0x279c09c0
abbrev AI:=B 1775
abbrev AJ:=B 2029
abbrev AK:=0x485380cc0
abbrev AL:=0xb7ac40300
abbrev AM:=[(Ai,11)]
abbrev AN:=B 2023
abbrev AO:=B 1967
abbrev AP:=[(Am,12)]
abbrev AQ:=B 1903
abbrev AR:=[(Ai,12)]
abbrev AS:=B 1519
abbrev AT:=[(vH,12)]
abbrev AU:=B 1007
abbrev AV:=[(AA,11),(AB,10),(AC,9),(xV,9),(AF,9),(wd,9),(AG,8),(AH,8)]
abbrev AW:=B 4091
abbrev AX:=0x1c01c700
abbrev AY:=0x1c01c71c
abbrev AZ:=[(AX,6)]
abbrev A6:=0x1e01e79e
abbrev A7:=0x401e494
abbrev Ba:=0x1a00030a
abbrev Bb:=[(AY,8)]
abbrev Bc:=0x3cf00f3c0
abbrev Bd:=0x9e79e7000
abbrev Be:=0x134c04c0
abbrev Bf:=[(Be,6)]
abbrev Bg:=0x8e3023023
abbrev Bh:=0xaeb02b02b
abbrev Bi:=[(Bg,8)]
abbrev Bj:=0xbae02eb80
abbrev Bk:=0x1d75d740
abbrev Bl:=[(te,8)]
abbrev Bm:=0x2db6db40
abbrev Bn:=0x29a69a40
abbrev Bo:=0x2cb2cb000
abbrev Bp:=0x9a6026980
abbrev Bq:=0x9a69a6000
abbrev Br:=0xbefbefbc0
abbrev Bs:=0x853af8c0
abbrev Bt:=0xb6a840300
abbrev Bu:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev Bv:=[(Bc,9),(Bd,9),(Bj,9),(Bm,9),(Bn,8),(Bo,8),(Bp,8),(Bq,8)]
abbrev Bw:=0xfbefbe03e
abbrev Bx:=0xaebaeb000
abbrev By:=0x19659019
abbrev Bz:=0x1b6db01b
abbrev BA:=[(By,8)]
abbrev BB:=0xac0aeb02b
abbrev BC:=0x29a69029
abbrev BD:=0xa69a69029
abbrev BE:=[(BC,8)]
abbrev BF:=0xaaaaaa02a
abbrev BG:=0x238e3023
abbrev BH:=0xaebaeb02b
abbrev BJ:=[(Bh,9),(Bx,9),(BB,9),(BF,9),(BG,8),(BC,8)]
abbrev BK:=0x2528c631
abbrev BL:=0xf3cf3cf00
abbrev BM:=0xe00e38038
abbrev BN:=0x659019019
abbrev BO:=0x29a69000
abbrev BP:=0xc71031000
abbrev BQ:=0xe79e79039
abbrev BR:=0x401239031
abbrev BS:=0xa78c40008
abbrev BT:=[(By,8),(BC,8),(BM,8),(BN,8),(BO,6),(BP,6)]
abbrev BU:=0xe79e79e40
abbrev BV:=0x2e02ebae
abbrev BW:=0xb8002ebae
abbrev BX:=0xbae02e02e
abbrev BY:=0xa8002aaaa
abbrev BZ:=0xaaa02aaaa
abbrev B6:=[(BY,8)]
abbrev B7:=0xb2c02cb2c
abbrev B8:=0xbae02ebae
abbrev B9:=[(BV,9),(BW,9),(BX,9),(Bj,9),(BZ,9),(B7,9)]
abbrev Ca:=29127
abbrev Cb:=16383
abbrev Cc:=62415
abbrev Cd:=B 4090
abbrev Ce:=[(Ca,6)]
abbrev Cf:=0x175d7000
abbrev Cg:=B 4083
abbrev Ch:=B 4075
abbrev Ci:=0x2cb2cb
abbrev Cj:=0x28b0c1
abbrev Ck:=0x1c71c7000
abbrev Cl:=B 4059
abbrev Cm:=B 3965
abbrev Cn:=0x4d34d3000
abbrev Co:=B 4027
abbrev Cp:=0x555555000
abbrev Cq:=B 3067
abbrev Cr:=0xdb6db6000
abbrev Cs:=0xcf3cf3000
abbrev Ct:=0x5d75d7000
abbrev Cu:=0xd75d75000
abbrev Cv:=0x134d3000
abbrev Cw:=0xd00d34000
abbrev Cx:=0xdf7df7000
abbrev Cy:=0x4851b7000
abbrev Cz:=0x972c40000
abbrev CA:=[(Cf,9)]
abbrev CB:=[(Ck,9)]
abbrev CC:=[(Cn,9)]
abbrev CD:=[(Cp,9)]
abbrev CE:=B 3963
abbrev CF:=[(Bd,9),(Cr,9),(Cs,9),(Ct,9)]
abbrev CG:=[(Cs,9),(Cu,9),(Ct,9),(Bq,8),(Cv,6),(BP,6),(Cw,6)]
abbrev CH:=0x1a69a69a
abbrev CI:=0x29a490
abbrev CJ:=[(s3,7)]
abbrev CK:=0x134d3013
abbrev CL:=0x1b6db6db
abbrev CM:=[(tX,9),(CH,8),(CK,7)]
abbrev CN:=0xf00f3cf3c
abbrev CO:=0x175c0017
abbrev CP:=0x170005d7
abbrev CQ:=0x16000596
abbrev CR:=0x175c05d7
abbrev CS:=0x51804d5
abbrev CT:=0x12440102
abbrev CU:=[(tQ,7),(CO,7),(CP,7),(td,6),(CQ,6),(zQ,6)]
abbrev CV:=0x25294631
abbrev CW:=0x175d7017
abbrev CX:=0x7fffffffffffff
abbrev CY:=[(CK,7)]
abbrev CZ:=0x15555540
abbrev C0:=0x175d75d7
abbrev C1:=0x51974d5
abbrev C2:=0xfffffffffffffffffffff
abbrev C3:=[(CR,9),(CW,8),(CK,7),(CZ,7)]
abbrev C4:=0xd80db6db6
abbrev C5:=0x3cf3cf
abbrev C6:=0x38f0c5
abbrev C7:=[(tv,8)]
abbrev C8:=0x279e79c0
abbrev Da:=0x2baeb02b
abbrev Db:=0x3cf3cf00
abbrev Dc:=0xb80bae
abbrev Dd:=B 2045
abbrev De:=0x9a60009a6
abbrev Df:=0x9a6980980
abbrev Dh:=0x9809809a6
abbrev Di:=[(vR,9),(De,9),(Df,9),(Dh,9)]
abbrev Dj:=B 2046
abbrev Dk:=[(zS,9)]
abbrev Dl:=0x5c05c05d7
abbrev Dm:=0x5d75c05d7
abbrev Dn:=0x4851804d5
abbrev Do:=0x152440102
abbrev Dp:=[(Dl,10)]
abbrev Dq:=B 3007
abbrev Dr:=0x1c71c0007
abbrev Ds:=0x1c71c0000
abbrev Dt:=0x4d34c0000
abbrev Du:=[(CO,9)]
abbrev DA:=[(Dr,9)]
abbrev DB:=[(ti,9)]
abbrev DC:=[(tz,8),(Ds,7),(Dt,7),(CO,7),(wq,7)]
abbrev DD:=0x4c04c0013
abbrev DE:=0x580580016
abbrev DF:=[(CO,8),(tG,8),(sE,7),(wq,7),(DD,6),(DE,6)]
abbrev DG:=0x5d75c05c0
abbrev DH:=[(tH,10),(DG,10)]
abbrev DI:=[(tH,10)]
abbrev DJ:=[(uK,9)]
abbrev DK:=[(Dl,10),(DG,10)]
abbrev DL:=[(DG,10)]
abbrev DM:=0x1c70001c7
abbrev DN:=0x4d30004d3
abbrev DO:=0x555000555
abbrev DP:=0x5d70005d7
abbrev DQ:=0x4850004d5
abbrev DR:=0x152000102
abbrev DS:=[(DM,7),(tF,7),(CP,7),(DN,7),(DO,7)]
abbrev DT:=[(DP,9),(CR,9),(Dl,9),(ti,8),(vp,8),(tG,8),(uC,7),(tQ,7)]
abbrev DU:=[(ti,8),(sU,7),(s7,7)]
abbrev DV:=0x4d34c04c0
abbrev DW:=0x4c04c04d3
abbrev DX:=0x4d34c04d3
abbrev DY:=[(ti,8),(tQ,7),(DV,7),(DW,7)]
abbrev DZ:=0xcf3cc0cf3
abbrev EA:=[(tj,9),(DX,9)]
abbrev EB:=0x279c09e7
abbrev EC:=0xd80d80db6
abbrev ED:=0x1c70071c
abbrev EE:=0x1d74001d
abbrev EF:=0x74075d
abbrev EG:=0x1d74075d
abbrev EH:=0x5300455
abbrev EI:=0x18440308
abbrev EJ:=[(te,8),(ED,7),(EE,7),(EF,7)]
abbrev EK:=0x9e70009e7
abbrev EL:=0xdb6000db6
abbrev EM:=0xd75d40d40
abbrev EN:=0xdf7dc0df7
abbrev EO:=[(Dm,11),(DZ,10),(EB,9),(EC,9),(EK,9),(EL,9),(EM,9),(uB,9)]
abbrev EP:=0xa80aaa02a
abbrev EQ:=0x1e00079e
abbrev ER:=[(EQ,7)]
abbrev ES:=0x279e7027
abbrev ET:=0x2db6d02d
abbrev EU:=0xbefbef02f
abbrev EV:=0x853af025
abbrev EW:=0xb6a84000a
abbrev EX:=[(yY,11),(EP,8),(Bd,8),(ES,8),(ET,8)]
abbrev EY:=0x139ce70
abbrev EZ:=0x6c06c001b
abbrev E7:=[(vv,9),(s8,8),(ti,8),(EZ,8)]
abbrev E8:=[(wg,10)]
abbrev E9:=0x6db6c06c0
abbrev Fw:=0x4812804c0
abbrev Fx:=0x25a440200
abbrev Fy:=[(vz,9),(sP,8)]
abbrev Fz:=0xefbec0ec0
abbrev FA:=0x481280cc0
abbrev FB:=0xa7ac40200
abbrev FC:=[(E9,10)]
abbrev FD:=0xefbec0efb
abbrev FE:=0x481280cf1
abbrev FG:=0xa7ac4020a
abbrev FH:=0xfffffffffffffffffffffffffffffffffffffff
abbrev FI:=[(vM,11),(Fz,11)]
abbrev FJ:=B 3903
abbrev FK:=B 3775
abbrev FL:=B 3327
abbrev FM:=B 2815
abbrev FN:=0x15540555
abbrev FO:=0x1c00071c
abbrev FP:=[(EF,9)]
abbrev FQ:=[(te,9)]
abbrev FR:=[(FN,8),(EE,8),(td,7),(FO,6),(tu,6)]
abbrev FT:=0x3df40f7d
abbrev FU:=[(EG,10)]
abbrev FV:=0xec0ec0efb
abbrev FW:=[(tj,10)]
abbrev FX:=[(FV,11),(vM,11)]
abbrev FY:=[(wd,9)]
abbrev FZ:=B 4030
abbrev F0:=[(tS,6)]
abbrev F1:=0x6db00001b
abbrev F2:=[(s8,9)]
abbrev F3:=[(EZ,9)]
abbrev F4:=[(vv,8),(ti,8),(EZ,8),(wV,7),(s8,7),(F1,7)]
abbrev F5:=0x6db6c06db
abbrev F6:=0x4812804d1
abbrev F7:=0x25a44020a
abbrev Ga:=B 4085
abbrev Gb:=0xd34034d
abbrev Gc:=[(tu,6)]
abbrev Gd:=0x70071c
abbrev Gf:=[(Gb,9)]
abbrev Gg:=[(td,7),(wt,7),(EF,7),(tu,6),(Gd,6),(tc,6),(sN,6)]
abbrev Gh:=0x6c06c06db
abbrev Gi:=[(tT,8),(ED,8),(EE,8),(EF,8),(te,8)]
abbrev Gj:=B 4061
abbrev Gk:=0x6db0006db
abbrev Gl:=[(DN,7),(F1,7)]
abbrev Gm:=[(Gh,10)]
abbrev Gn:=[(As,9)]
abbrev Go:=B 4029
abbrev Gp:=[(Gh,9),(tX,9),(vz,8),(tQ,8),(Gk,8),(DW,7),(DN,7),(xK,6)]
abbrev Gq:=[(wg,10),(E9,10)]
abbrev Gr:=[(Gh,10),(wg,10),(tX,10),(E9,10),(vv,9),(tQ,8),(tT,8),(s3,8),(As,8)]
abbrev Gs:=[(Gh,10),(wg,10)]
abbrev Gu:=0x4d3000013
abbrev Gv:=0x69a680000
abbrev Gw:=[(EZ,8),(Gu,7),(vs,6),(Gv,6),(DD,6)]
abbrev Gx:=0x6c06c06c0
abbrev Gy:=0x659000640
abbrev Gz:=[(wg,10),(DX,9),(sY,7),(sP,7),(DV,7),(Gx,7),(DW,7),(Gy,6)]
abbrev GA:=[(tX,9),(ti,8),(EZ,8),(As,7),(xU,7),(vz,7),(tQ,7),(DV,7),(Gx,7),(DW,7),(DN,7),(s3,7)]
abbrev GB:=0x842108421084210
abbrev GE:=[(F5,11)]
abbrev GF:=0x2db40b6d
abbrev GG:=0xb6db40b6d
abbrev GH:=0x5300865
abbrev GI:=0xb68840308
abbrev GJ:=[(GF,10)]
abbrev GK:=0xebae80eba
abbrev GM:=[(yO,11),(GK,11)]
abbrev GN:=[(tV,7),(Be,6)]
abbrev GO:=[(yC,8)]
abbrev GP:=[(Aq,7)]
abbrev GQ:=0x3cf00f3c
abbrev GR:=[(ED,7),(vR,7)]
abbrev GS:=0xac0ac0aeb
abbrev GT:=[(yN,9)]
abbrev GU:=[(yD,9),(xV,9),(xJ,9),(yN,8),(GS,8),(As,7),(xU,7),(vT,7)]
abbrev GV:=[(yO,11),(F5,11)]
abbrev GW:=0xe80e80eba
abbrev GX:=0xe38e00038
abbrev GY:=0xe79e40039
abbrev GZ:=[(vv,9),(GX,8),(wO,7)]
abbrev G0:=0xe79e40e40
abbrev G1:=[(F5,12),(GW,10),(xJ,10),(GY,10),(G0,10),(tj,9)]
abbrev G2:=[(wd,9),(wW,9),(tj,9),(sU,7),(s7,7),(wN,6),(wO,6)]
abbrev Ha:=[(vM,11)]
abbrev Hb:=0xb6db40b40
abbrev Hc:=0x5300840
abbrev Hd:=0xb68840300
abbrev He:=[(AC,8)]
abbrev Hf:=0xebae8003a
abbrev Hg:=0xefb00003b
abbrev Hh:=[(wg,10),(Hf,9),(wW,9),(tj,9),(Hg,9)]
abbrev Hi:=[(wF,7)]
abbrev Hj:=[(xJ,9),(GS,8),(wW,8),(yD,8)]
abbrev Hk:=0xb6db4002d
abbrev Hl:=0x965940965
abbrev Hm:=0xb2cb00b2c
abbrev Hn:=0x34034034d
abbrev Ho:=[(GF,9),(AC,8),(Hk,8),(Hl,8),(Hm,8),(Hn,7)]
abbrev Hp:=[(F5,11),(yO,10),(GK,10),(tj,9),(xJ,9),(y3,8)]
abbrev Hq:=0xf7df40f7d
abbrev Hr:=[(uC,8)]
abbrev Hs:=0xbae000bae
abbrev Ht:=0x75d74075d
abbrev Hu:=0x7df7c07df
abbrev Hv:=0x4853804d5
abbrev Hw:=0x35a44030a
abbrev Hx:=[(F5,12),(Ht,12)]
abbrev Hy:=0x19659000
abbrev Hz:=0x659659000
abbrev HA:=[(Hy,6)]
abbrev HB:=0x71c71c000
abbrev HC:=0x75d75d000
abbrev HD:=[(Hz,9),(Cp,9),(HB,9)]
abbrev HE:=0x75d75d740
abbrev HF:=[(HC,11)]
abbrev HG:=0x3cf3c03c0
abbrev HH:=0x2cb2c0
abbrev HI:=[(HH,6)]
abbrev HJ:=0x2cb00b
abbrev HK:=[(sV,7),(HJ,6)]
abbrev HL:=0x5c00005d7
abbrev HM:=0x1c00001c7
abbrev HN:=[(CP,9)]
abbrev HO:=[(DM,9)]
abbrev HP:=[(HL,9)]
abbrev HQ:=[(HM,7),(tF,7),(CP,7),(DO,7),(CQ,6),(Gu,6)]
abbrev HR:=0xf3c03c0
abbrev HS:=[(Ht,11),(HG,10),(tH,10),(DP,10),(tv,9),(HR,9),(wd,9),(CR,9)]
abbrev HT:=B 3070
abbrev HU:=[(ti,9),(tz,9),(wq,9),(uK,9)]
abbrev HV:=0x7df7c001f
abbrev HW:=0x485380015
abbrev HX:=0x35a44000a
abbrev HY:=0x7df7c07c0
abbrev HZ:=B 3579
abbrev Ia:=[(Hz,9),(BC,9),(BM,9)]
abbrev Ib:=0xe00e00e00
abbrev Ic:=0xa78c40200
abbrev Id:=[(vz,9),(sN,7),(Ar,7),(Ib,7)]
abbrev Ie:=[(G0,11)]
abbrev If:=0xf7df4003d
abbrev Ig:=0xf3c03cf
abbrev Ih:=[(tv,9)]
abbrev Ii:=0x78079e
abbrev Ij:=[(Ii,9)]
abbrev Ik:=B 3831
abbrev Il:=0x1f7c07df
abbrev Im:=0x53804d5
abbrev In:=0x1a44030a
abbrev Io:=[(Ig,10)]
abbrev Ip:=[(Ig,10),(uF,10),(zT,10),(tQ,9),(CO,9)]
abbrev Iq:=[(Ig,10),(uF,10),(EG,10),(zS,9)]
abbrev Ir:=[(uF,10),(EG,10),(tX,10),(zT,10),(tv,9)]
abbrev Is:=[(EG,10),(tX,10),(zT,10),(tv,9),(Ii,9),(tQ,8),(sP,8),(CO,8),(EE,8),(tB,8)]
abbrev It:=0x2108421084210
abbrev Iu:=0x2fbc0bef
abbrev Iv:=0xbefbc0bef
abbrev Iw:=0x853808e5
abbrev Ix:=0xb6a84030a
abbrev Iy:=[(Iu,12)]
abbrev Iz:=0xfbef80fbe
abbrev IA:=[(wg,10),(tH,10)]
abbrev IB:=[(CR,10),(uF,10)]
abbrev IC:=0x1c71c01c0
abbrev ID:=0x16580580
abbrev IE:=0x555000540
abbrev IF:=0x596580000
abbrev IG:=B 3823
abbrev IH:=[(IC,9),(td,7),(ID,7),(IE,7),(IF,7)]
abbrev II:=[(DG,11)]
abbrev IJ:=0x1c70001c0
abbrev IK:=0x5d70005c0
abbrev IL:=0x596000016
abbrev IM:=[(IJ,7),(Gu,7)]
abbrev IN:=[(IK,8),(IJ,7),(IE,7),(tF,7),(CQ,6),(Gu,6),(IL,6)]
abbrev IP:=0x79e78001e
abbrev IQ:=0x7c07df
abbrev IS:=0x596580596
abbrev IT:=[(HV,11)]
abbrev IU:=[(Il,11)]
abbrev IV:=[(Dm,12)]
abbrev IW:=[(Ht,12)]
abbrev IX:=[(vD,10),(tH,10),(DP,10),(IC,9),(wd,9),(uF,9),(IP,9),(CR,9),(EG,9),(tX,9),(IS,9)]
abbrev IY:=0x42108421084210
abbrev IZ:=0x4e739ce739ca52
abbrev I9:=[(HR,9)]
abbrev Ja:=[(zT,10),(tv,9)]
abbrev Jb:=0x9e79c09e7
abbrev Jc:=[(Jb,11),(yO,11)]
abbrev Jd:=[(Iu,11)]
abbrev Je:=[(yY,11)]
abbrev Jf:=[(Ii,7)]
abbrev Jg:=[(De,8),(Ak,8),(yI,8),(Hm,8),(vR,7),(vV,7)]
abbrev Jh:=0x3ae80eba
abbrev Ji:=0x3cf0003cf
abbrev Jj:=[(yO,10),(Ai,10),(GG,10),(EB,9),(EK,9),(xJ,9),(uB,9),(AC,8),(De,8),(wW,8),(Ak,8),(Ji,8)]
abbrev Jk:=[(uF,9),(sP,8),(tv,8),(te,8),(tS,7)]
abbrev Jl:=0x7c07c07df
abbrev Jm:=0xffffc0fff
abbrev Jn:=0x485380cf5
abbrev Jo:=0xb7ac4030a
abbrev Jp:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Jq:=[(Hu,13)]
abbrev Jr:=[(Iv,13)]
abbrev Js:=[(Iz,13)]
abbrev Jt:=[(FD,12)]
abbrev Ju:=[(Fz,12)]
abbrev Jv:=[(Iz,12),(Il,11),(Jl,11),(yO,11),(vv,9),(vz,9)]
abbrev Jw:=B 3835
abbrev Jx:=0xd00d34d00
abbrev Jy:=0xd34034d00
abbrev Jz:=0x16596580
abbrev JA:=0x596596000
abbrev JB:=0xdb6db6d80
abbrev JC:=[(Bp,9),(Jx,9),(Jy,9),(Jz,8),(JA,8)]
abbrev JD:=0x4c04d3
abbrev JE:=0x5c05d7
abbrev JF:=[(JD,6)]
abbrev JG:=[(zS,9),(JE,9),(CO,9)]
abbrev JH:=0x9e79e7027
abbrev JI:=0x6db6db000
abbrev JJ:=B 3935
abbrev JK:=0x3c03c03cf
abbrev JL:=0x74074075d
abbrev JM:=0x1c71c01c7
abbrev JN:=B 4055
abbrev JO:=[(Jl,11)]
abbrev JP:=[(HY,11)]
abbrev JQ:=[(F5,12)]
abbrev JR:=[(wg,10),(DG,10),(DP,10),(tz,9),(vC,9),(JK,9),(HG,9),(Dl,9),(Gh,9),(JL,9),(JM,9)]
abbrev JS:=0x1d75d75d
abbrev JT:=0x7ffffffffffffffffffffff
abbrev JU:=0x6c06db6db
abbrev JV:=0x6db6db6db
abbrev JW:=0x48129b4d1
abbrev JX:=0xfffffffffffffffffffffffffffffffffff
abbrev JY:=[(JU,11)]
abbrev JZ:=0x6db6db01b
abbrev J0:=0x48129b011
abbrev J1:=[(JZ,11)]
abbrev J2:=0x48129b000
abbrev J3:=0x25a440000
abbrev J4:=[(wd,9),(Bo,8)]
abbrev J5:=[(wg,10),(JI,10)]
abbrev J6:=0x6db6db6c0
abbrev J7:=0x48129b4c0
abbrev J8:=[(E9,10),(JI,10)]
abbrev J9:=[(JZ,11),(J6,11)]
abbrev Ka:=[(wd,8)]
abbrev Kb:=0x6c06db01b
abbrev Kc:=[(wg,10),(JI,9),(Kb,9),(CK,8)]
abbrev Kd:=[(JZ,11),(F5,11)]
abbrev Ke:=0x640659019
abbrev Kf:=0x659659019
abbrev Kg:=0x401219011
abbrev Kh:=[(vv,9),(By,8),(Ke,8)]
abbrev Ki:=[(Kf,10)]
abbrev Kj:=0x659659640
abbrev Kk:=[(Kj,10)]
abbrev Kl:=[(s3,8)]
abbrev Km:=0x69a69a01a
abbrev Kn:=0x4d34d3013
abbrev Ko:=[(wg,10),(Kb,9),(Km,9),(Kn,9)]
abbrev Kp:=0x6db01b01b
abbrev Kq:=0x6c06db6c0
abbrev Kr:=0x1f7c001f
abbrev Ks:=[(EE,7),(s8,7)]
abbrev Kt:=0x2cb2cb00b
abbrev Ku:=[(vv,7)]
abbrev Kv:=[(F5,11),(CL,10),(Kb,9),(Kn,9),(Kp,8),(Kq,8),(CH,8),(Kt,8),(Kf,8),(Kj,8)]
abbrev Kw:=0x75d75d75d
abbrev Kx:=0x279e79e7
abbrev Ky:=0x3c000f3cf
abbrev Kz:=0x74075d740
abbrev KA:=[(CR,10)]
abbrev KB:=0x1f7df7df
abbrev KC:=0xffffffffffffffffffffffffffffffffffff
abbrev KD:=[(C0,11),(JS,11)]
abbrev KE:=0x2fbefbef
abbrev KF:=[(Dm,11),(F5,11)]
abbrev KG:=0x5c05d7017
abbrev KH:=0x5d75d7017
abbrev KI:=[(KG,10)]
abbrev KJ:=0x7df7df01f
abbrev KK:=0x3fffffffffffffffffffffffffffffffffffff
abbrev KL:=[(KH,11),(JZ,11)]
abbrev KM:=0x7df7df7c0
abbrev KN:=0x1f7df7c0
abbrev KO:=[(zT,10)]
abbrev KP:=0x2fbefbc0
abbrev KQ:=[(KP,11)]
abbrev KR:=0x79e79e
abbrev KS:=0x1e79e79e
abbrev KT:=[(KR,10)]
abbrev KU:=0xdb6db6036
abbrev KV:=0xdf7df7037
abbrev KW:=[(KH,11),(KU,11)]
abbrev KX:=0xdf7df7dc0
abbrev KY:=[(wW,10),(sV,7),(tV,7),(yN,7),(yC,7)]
abbrev KZ:=0xfbefbef80
abbrev K0:=0xdf7000df7
abbrev K1:=0x485000cf5
abbrev K2:=[(EL,10),(DP,10)]
abbrev K3:=0x34d340340
abbrev K4:=[(K3,8)]
abbrev K5:=[(GF,10),(Hb,9),(Hk,9),(Hl,9)]
abbrev K6:=0xfbe000fbe
abbrev K7:=0xfff000fff
abbrev K8:=[(K0,11),(K6,11)]
abbrev K9:=0xf80fbefbe
abbrev La:=0x5c05d75d7
abbrev Lb:=[(tH,10),(wg,10)]
abbrev Lc:=[(HV,11),(uN,11)]
abbrev Ld:=[(IP,10),(wg,10)]
abbrev Lf:=[(wg,10),(GY,10)]
abbrev Lg:=[(HV,11),(vM,11)]
abbrev Lh:=[(IP,10)]
abbrev Li:=0x75d74001d
abbrev Lj:=[(Li,10),(tH,10)]
abbrev Lk:=0x7df00001f
abbrev Ll:=[(tF,7),(F1,7)]
abbrev Lm:=[(uB,9),(ti,8),(tG,8),(EZ,8),(y3,8),(Hk,8),(Kr,8),(Lk,8)]
abbrev Ln:=[(ti,8),(EZ,8)]
abbrev Lo:=B 2043
abbrev Lp:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Lq:=[(Br,12),(Bw,12),(BH,11),(BL,11),(BQ,11),(BU,11),(B8,11),(Cx,11),(CN,10),(C4,10),(BV,9),(BW,9),(C8,9),(Da,9),(Db,9),(BB,9),(Dc,9)]
abbrev Lr:=0x1084210842108421084210
abbrev Ls:=[(AA,11),(Dc,9),(EN,12),(EU,12),(FD,12),(Hq,12),(C4,10),(CN,10),(C8,9),(xJ,9),(EK,9),(AB,9),(Hs,9)]
abbrev Lu:=0x10842108421084210
abbrev Lv:=B 3063
abbrev Lw:=[(Br,12),(Bw,12),(Kw,12),(BH,11),(BL,11),(BQ,11),(BU,11),(B8,11),(Cx,11),(Kx,10),(C4,10),(Bz,9),(Bk,9),(Da,9),(Bm,9),(BV,9),(Db,9),(Ky,9),(Bc,9),(Ct,9),(Kb,9),(Kp,9),(Kz,9)]
abbrev Lx:=0x42108421084210842108421084210
abbrev Ly:=[(KE,12),(Hu,12),(KM,12),(Br,12),(KX,12),(KZ,12),(Hq,12),(Iv,12),(Iz,12),(K7,12),(JV,12),(C0,11)]
abbrev Lz:=0x9ca5294a5294a52
abbrev LA:=[(Hu,12),(KJ,12),(EU,12),(KV,12),(K9,12),(Bw,12),(FD,12),(Iv,12),(Iz,12),(K7,12),(Kw,12),(La,11)]
abbrev LB:=[(Hu,12),(EN,12),(FD,12),(Hq,12),(Iv,12),(Iz,12),(uU,12),(zP,12),(CN,10),(CR,9),(tX,9),(Bk,9),(GF,9),(Bm,9),(Dl,9),(DP,9),(Ct,9),(Gh,9),(Kb,9),(wg,9),(JL,9),(EK,9)]
abbrev LC:=0x2108421084210842108421084210
lemma LD:((((((((((j2 sE sG sH sI)&&(j2 sK 0x1080031 0x32c40002 sL))&&(j2 sP sQ sR sS))&&(j2 sV sW sX sI))&&((((j2 s3 s4 s5 sL)&&(j2 s8 s9 ta sL))&&(j2 te tf tg sS))&&(j2 tj tk tm tn)))&&((((j2 tv tw tx sL)&&(j2 tB tC tD sL))&&(j2 tH tI tJ tn))&&(j2 tN tO tP sS)))&&((((j2 tQ tR sH sL)&&(j2 tT 0x1200451 0x18440208 sS))&&(j2 tX tY tZ t4))&&(j2 uF uG uH t4)))&&(((((((j2 uN uO uQ uR)&&(j2 uU uV uW uX))&&(j2 vs 0x401200000 vt vu))&&(j2 vv vw vx sL))&&((((j2 vD 0x405300440 vE tn)&&(j2 vH vI vJ vK))&&(j2 vX vY vZ v4))&&(j2 wg wh wi tn)))&&((((j2 vM wm wn vK)&&(j2 wy 57476 778 sI))&&(j2 wP wQ wR wS))&&(j2 wW wX wY wZ)))&&((((j2 xK xL xM sI)&&(j2 xN 0x280c80 0x3ac00200 sL))&&(j2 xV xW xX tn))&&(j2 yD yE yF tn))))&&(((((((j2 yI yJ yK yL)&&(j2 yO yP yQ v4))&&(j2 zQ 0x1800c5 0x40102 vu))&&(j2 zT zU zV zW))&&((((j2 zP AK AL uX)&&(j2 AY 0x401c414 0x18000308 sL))&&(j2 A6 A7 Ba tn))&&(j2 Bh 0x8102b021 0xa6a00000a t4)))&&((((j2 Bk 0x531d440 tg wZ)&&(j2 Br Bs Bt Bu))&&(j2 Bz 0x129b011 ta tn))&&(j2 BD 0x1229021 wR zW)))&&((((j2 BH 0x812ab021 wY uR)&&(j2 BQ BR BS uR))&&(j2 BZ 0x8002a8a0 0xa2a00020a zW))&&(j2 B8 0x8402e8a4 0xb2a00030a uR))))&&(((((((j2 Ca 28869 258 Cb)&&(j2 Cc 61637 778 wS))&&(j2 Ci Cj sX wS))&&(j2 Cx Cy Cz v4))&&((((j2 CH CI s5 zW)&&(j2 CL 0x129b4d1 tZ vK))&&(j2 CR CS CT wZ))&&(j2 CW 0x5197015 sH CX)))&&((((j2 C0 C1 CT C2)&&(j2 C5 C6 tx CX))&&(j2 Dm Dn Do vK))&&(j2 DP DQ DR wZ)))&&((((j2 DX 0x4810804d1 0x52440002 yL)&&(j2 DZ 0x481080cf1 tm v4))&&(j2 EG EH EI tn))&&(j2 EN 0x485180cf5 0x972c40102 Bu))))=true:=by decide +kernel
lemma LE:((((((((j2 EU EV EW Bu)&&(j2 E9 Fw Fx t4))&&(((j2 Fz FA FB v4)&&(j2 FD FE FG FH))&&(j2 FT 0x5300c75 0x38c40308 v4)))&&(((j2 F5 F6 F7 uR)&&(j2 Gb 0x5300045 0x8040308 sL))&&(j2 Gk 0x4810004d1 0x25a00020a t4)))&&(((j2 GG GH GI v4)&&(j2 GQ 0x4300c34 0x38c00308 t4))&&(j2 GY 0x401200031 BS wZ)))&&((((((j2 Hb Hc Hd wZ)&&(j2 Hu Hv Hw FH))&&(j2 Hz 0x401219000 vt sS))&&(((j2 HC 0x40531d000 0x358440000 tn)&&(j2 HE 0x40531d440 vE v4))&&(j2 HJ 0x28b001 0x4000a vu)))&&(((j2 HV HW HX uR)&&(j2 G0 0x401200c40 Ic wZ))&&(j2 BU 0x401239c40 Ic uR)))&&(((j2 Ig 0x53800c5 0xa04030a tn)&&(j2 Il Im In v4))&&(j2 Iv Iw Ix FH))))&&(((((j2 DG 0x4851804c0 0x152440100 tn)&&(j2 IQ 0x3804d5 0x44030a yL))&&(((j2 Jh 0x280cb0 0x3ac0020a tn)&&(j2 Jm Jn Jo Jp))&&(j2 JB 0x4841b6c80 0x932c00100 vK)))&&(((j2 JE 0x1804d5 0x440102 wS)&&(j2 JS 0x531d455 EI JT))&&(j2 JV JW F7 JX)))&&(((j2 JZ J0 wi v4)&&(j2 JI J2 J3 tn))&&(j2 J6 J7 Fx vK))))&&((((((j2 Kf Kg vx zW)&&(j2 Kr 0x5380015 ta zW))&&(j2 KB 0x539f4d5 In KC))&&(((j2 KH 0x485197015 tJ JT)&&(j2 KJ 0x48539f015 HX KK))&&(j2 KN 0x539f4c0 zV JT)))&&(((j2 KS 0x439e494 uH vK)&&(j2 KV 0x4851b7035 uQ KK))&&(j2 K0 K1 0x972000102 vK)))&&(((j2 K7 K1 0xb7a00030a KC)&&(j2 Lk 0x485000015 0x35a00000a zW))&&(j2 c9 g4 Jo Lp))))=true:=by decide +kernel
lemma LF:((((((((((a7 sE 0 0 6 dg)&&(a7 sK 16 16 7 sM))&&(a7 sP 16 16 7 sT))&&(a7 sV 0 0 6 dg))&&((((a7 s3 16 16 7 s6)&&(a7 s8 16 16 7 sM))&&(a7 sV 0 0 5 dg))&&(a7 sE 0 0 5 dg)))&&((((a7 te 16912 17969 7 th)&&(a7 tj tq tr 9 tp))&&(a7 tv 528 561 8 ty))&&(a7 tB 16 16 7 tE)))&&((((a7 tH tL tM 9 tK)&&(a7 tN 16 16 7 tE))&&(a7 tQ 16 16 7 sM))&&(a7 tT 16 16 7 tU)))&&(((((((a7 sP 16 16 7 tW)&&(a7 tX t7 uA 9 t6))&&(a7 uF 528 560 9 uI))&&(a7 uN uT 0x9ce728c631 11 uS))&&((((a7 uU 16 16 12 uY)&&(a7 uN 528 528 10 uZ))&&(a7 te 16 17 8 vo))&&(a7 te 16 17 8 sT)))&&((((a7 vs 0 0 5 dg)&&(a7 vv 16 18 8 vy))&&(a7 vv 528 561 8 vB))&&(a7 vD tL vG 10 vF)))&&((((a7 vH 16 16 11 vL)&&(a7 sP 528 561 8 vQ))&&(a7 sP 16 17 8 sT))&&(a7 vX tL v6 11 v5))))&&(((((((a7 wg tL wk 10 wj)&&(a7 vM 16 16 11 wo))&&(a7 tQ 16 17 8 sM))&&(a7 te 528 561 8 wv))&&((((a7 te 16 17 8 wx)&&(a7 wy 0 0 5 dg))&&(a7 tv 16 18 8 wB))&&(a7 tH tq tr 10 wC)))&&((((a7 uN 16 16 11 wD)&&(a7 s8 16 17 8 sM))&&(a7 s8 16 18 8 wH))&&(a7 wP 16 16 7 wT)))&&((((a7 s8 16 16 6 wH)&&(a7 wW 16 16 9 xA))&&(a7 wW 16 16 9 xB))&&(a7 wW 528 593 9 xD))))&&(((((((a7 wW t7 xF 9 xE)&&(a7 tN 16 18 8 xH))&&(a7 xK 0 0 4 dg))&&(a7 xN 16 19 8 xP))&&((((a7 wW 16 17 8 xT)&&(a7 xV 16 16 8 xY))&&(a7 sP 16 16 6 xZ))&&(a7 tQ 16 16 6 wH)))&&((((a7 tB 16 16 6 xH)&&(a7 s3 16 16 6 x3))&&(a7 tX yB 0x1294a518c631 8 yA))&&(a7 yD 16 16 7 yG)))&&((((a7 yI 528 528 7 yM)&&(a7 yO 16 16 10 yR))&&(a7 yO 16 17 10 yS))&&(a7 yO 16 16 10 yU))))=true:=by decide +kernel
lemma LG:((((((((((a7 yO 16 17 10 yV)&&(a7 yO uT 0x9ce529c631 10 yX))&&(a7 tv 16 17 7 xH))&&(a7 uU 16 17 12 zF))&&((((a7 uU 16 16 12 zJ)&&(a7 uU 16 16 12 zL))&&(a7 uU uT 0xa52939ce51 12 zO))&&(a7 zQ 0 0 5 dg)))&&((((a7 tv 16912 18993 8 zR)&&(a7 zT 16912 17968 9 zX))&&(a7 vX 16 16 10 zZ))&&(a7 vX 528 528 10 Al)))&&((((a7 tB 16 17 8 tE)&&(a7 yO 16 17 10 Au))&&(a7 yO 16 17 10 Aw))&&(a7 yO Az 0x4e7394e71 10 Ay)))&&(((((((a7 yI 16 16 8 AE)&&(a7 zP 16 17 12 AM))&&(a7 zP 16 16 12 AP))&&(a7 zP 16 16 12 AR))&&((((a7 zP 16 16 12 AT)&&(a7 zP uT 0xa52739ce51 12 AV))&&(a7 AY 16 17 7 AZ))&&(a7 A6 16 16 8 Bb)))&&((((a7 tQ 16 17 7 Bf)&&(a7 Bh 16 16 8 Bi))&&(a7 Bk 16 16 8 Bl))&&(a7 Br uT 0x9ce7394a52 11 Bv)))&&((((a7 Bz 16 16 8 BA)&&(a7 BD 16 16 8 BE))&&(a7 BH t7 BK 10 BJ))&&(a7 BQ t7 0x29494a52 10 BT))))&&(((((((a7 BZ 16 16 8 B6)&&(a7 B8 t7 uA 10 B9))&&(a7 Ca 0 0 5 dg))&&(a7 Cc 16 18 8 Ce))&&((((a7 Ci 16 18 8 xH)&&(a7 tQ 16 18 8 Bf))&&(a7 Cx 16 17 10 CA))&&(a7 Cx 16 17 10 CB)))&&((((a7 Cx 16 17 10 CC)&&(a7 Cx 16 17 10 CD))&&(a7 Cx tL vG 10 CF))&&(a7 Cx Az 0x529494631 10 CG)))&&((((a7 CH 16 16 7 CJ)&&(a7 CL 16912 18992 9 CM))&&(a7 Ci 16 16 6 xH))&&(a7 CR t7 CV 8 CU))))&&(((((((a7 CW 16 16 7 CY)&&(a7 C0 tL 0x94a30 9 C3))&&(a7 C5 16 16 8 C7))&&(a7 sP 16 17 8 tW))&&((((a7 vX tL v6 11 Di)&&(a7 CR 16 16 9 Dk))&&(a7 Dm 16 16 10 Dp))&&(a7 tH 16 16 9 Du)))&&((((a7 tH 16 16 9 DA)&&(a7 tH 16 16 9 DB))&&(a7 tH tq 0x1294a51 9 DC))&&(a7 tH t7 xF 9 DF)))&&((((a7 Dm 528 528 10 DH)&&(a7 Dm 16 16 10 DI))&&(a7 tH 16 16 9 DJ))&&(a7 Dm 528 528 10 DK))))=true:=by decide +kernel
lemma LH:((((((((((a7 Dm 16 16 10 DL)&&(a7 DP tq tr 8 DS))&&(a7 tv 16 16 6 xH))&&(a7 Dm uT 0x9ce5294631 10 DT))&&((((a7 tj 16912 17968 8 DU)&&(a7 DX tL tM 8 DY))&&(a7 DZ 528 528 9 EA))&&(a7 EG tL tM 8 EJ)))&&((((a7 EN uT 0x94a5294a30 11 EO)&&(a7 A6 16 16 7 ER))&&(a7 EU tq EY 11 EX))&&(a7 wg tL tM 9 E7)))&&((((a7 vM 16 16 10 E8)&&(a7 E9 528 560 9 Fy))&&(a7 Fz 16 16 10 FC))&&(a7 FD 528 528 11 FI)))&&(((((((a7 tB 16 18 8 xH)&&(a7 Ci 16 16 7 tE))&&(a7 xK 0 0 5 dg))&&(a7 EG 16 16 9 FP))&&((((a7 EG 16 16 9 FQ)&&(a7 EG tq 0x139ca31 9 FR))&&(a7 FT 16 16 10 FU))&&(a7 vM 16 16 10 FW)))&&((((a7 FD 528 528 11 FX)&&(a7 wg 16 16 9 FY))&&(a7 E9 16 16 9 FY))&&(a7 vv 16 17 7 F0)))&&((((a7 wg 16 16 9 F2)&&(a7 wg 16 16 9 xB))&&(a7 wg 16 16 9 F3))&&(a7 wg t7 CV 9 F4))))&&(((((((a7 F5 16 16 10 E8)&&(a7 Gb 16 18 8 Gc))&&(a7 EG 16 16 9 Gf))&&(a7 EG Az 0x4e739ca52 9 Gg))&&((((a7 EG tq tr 9 Gi)&&(a7 sP 16 18 8 Bf))&&(a7 Gk 528 528 7 Gl))&&(a7 F5 16 16 10 Gm)))&&((((a7 F5 16 16 10 FC)&&(a7 F5 16 17 10 Gn))&&(a7 F5 uT 0xa4e7294a31 10 Gp))&&(a7 F5 528 528 10 Gq)))&&((((a7 F5 yB 0x139ce728c631 11 Gr)&&(a7 F5 528 528 10 Gs))&&(a7 wg tq 0x139ce51 9 Gw))&&(a7 F5 uT 0xa4e739ce30 10 Gz))))&&(((((((a7 vv 16 16 6 F0)&&(a7 F5 GB 0x9ce739ce739ca51 10 GA))&&(a7 FD 16 16 11 GE))&&(a7 GG 16 16 10 GJ))&&((((a7 FD 528 528 11 GM)&&(a7 sP 528 593 8 GN))&&(a7 yD 16 16 8 GO))&&(a7 xV 16 17 8 GP)))&&((((a7 GQ 528 528 7 GR)&&(a7 yO 16 17 10 Gn))&&(a7 yO 16 17 10 GT))&&(a7 yO uT 0x9ce7294631 10 GU)))&&((((a7 FD 528 528 11 GV)&&(a7 GY 16912 18992 9 GZ))&&(a7 FD t7 0x27294a50 12 G1))&&(a7 vM Az 0x52939c631 10 G2))))=true:=by decide +kernel
lemma LI:((((((((((a7 FD 16 16 11 Ha)&&(a7 Hb 16 16 8 He))&&(a7 vM tq 0x118c630 10 Hh))&&(a7 wW 16 16 7 Hi))&&((((a7 yO tL tM 9 Hj)&&(a7 GG t7 0x2518c630 9 Ho))&&(a7 FD t7 0x27294630 11 Hp))&&(a7 uF 16 16 8 Hr)))&&((((a7 Hu 528 528 12 Hx)&&(a7 Hz 16 18 8 HA))&&(a7 HC 16912 17969 10 HD))&&(a7 HE 16 16 11 HF)))&&((((a7 Ci 16 17 8 tE)&&(a7 Ci 16 18 8 HI))&&(a7 HJ 0 0 5 dg))&&(a7 Ci 528 593 8 HK)))&&(((((((a7 DP 16 16 9 HN)&&(a7 DP 16 16 9 HO))&&(a7 DP 16 16 9 HP))&&(a7 DP t7 0x27394a52 9 HQ))&&((((a7 Hu uT 0x9ce7394a51 12 HS)&&(a7 tH tL vG 10 HU))&&(a7 HV 16 16 11 wD))&&(a7 F5 16 16 11 wo)))&&((((a7 HV 16 16 11 wo)&&(a7 BQ 16912 19026 11 Ia))&&(a7 G0 tL 0x9ce71 10 Id))&&(a7 BU 16 16 11 Ie)))&&((((a7 Fz 16 16 11 Ie)&&(a7 Ig 16 16 9 Ih))&&(a7 uF 16 16 9 Ij))&&(a7 tv 16 17 8 tE))))&&(((((((a7 Il 16 17 11 Io)&&(a7 Il tq 0x1294631 11 Ip))&&(a7 Il tL wk 11 Iq))&&(a7 Il tq 0x128c631 11 Ir))&&((((a7 Il It 0x2739ce7294631 11 Is)&&(a7 Iv 16 16 12 Iy))&&(a7 vH 16 16 11 Ie))&&(a7 HV 528 528 10 IA)))&&((((a7 Il 528 528 10 IB)&&(a7 DG tq 0x139ce71 10 IH))&&(a7 Dm 16 16 11 II))&&(a7 DP 528 594 9 IM)))&&((((a7 DP Az 0x4e7394a51 9 IN)&&(a7 IQ 16 16 8 C7))&&(a7 Hu 16 17 12 IT))&&(a7 Hu 16 17 12 IU))))&&(((((((a7 Hu 16 16 12 IV)&&(a7 Hu 16 16 12 IW))&&(a7 Hu IY IZ 12 IX))&&(a7 zT 16 16 9 I9))&&((((a7 Il 528 560 10 Ja)&&(a7 Iv 528 528 11 Jc))&&(a7 Iv 16 16 11 Jd))&&(a7 Iv 16 16 11 AM)))&&((((a7 Iv 16 16 11 Je)&&(a7 uF 16 16 7 Jf))&&(a7 vX t7 BK 9 Jg))&&(a7 Jh 16 16 7 CJ)))&&((((a7 Iv GB 0x9ce739ca5294631 11 Jj)&&(a7 Il tq 0x1394a51 10 Jk))&&(a7 Jm 16 16 13 Jq))&&(a7 Jm 16 16 13 Jr))))=true:=by decide +kernel
lemma LJ:((((((((((a7 Jm 16 16 13 Js)&&(a7 Jm 16 17 13 Jt))&&(a7 Jm 16 17 13 zJ))&&(a7 Jm 16 17 13 Ju))&&((((a7 Jm t7 0x29494a51 13 Jv)&&(a7 JB tq 0x139ca52 11 JC))&&(a7 JE 16 18 8 JF))&&(a7 CR 16912 17969 10 JG)))&&((((a7 Hu 16 17 12 JO)&&(a7 Hu 16 17 12 JP))&&(a7 Hu 16 16 12 JQ))&&(a7 Hu IY IZ 12 JR)))&&((((a7 JS 16 16 10 FU)&&(a7 JV 16 16 11 JY))&&(a7 JV 16 16 11 GE))&&(a7 JV 16 16 12 JQ)))&&(((((((a7 JZ 16 16 10 E8)&&(a7 JV 16 16 11 J1))&&(a7 JI 528 560 9 J4))&&(a7 JZ 528 528 10 J5))&&((((a7 J6 528 528 10 J8)&&(a7 JV 528 528 11 J9))&&(a7 JI 16 16 8 Ka))&&(a7 JZ tL 0x94630 10 Kc)))&&((((a7 JV 528 528 11 Kd)&&(a7 Kf 16912 17968 9 Kh))&&(a7 JZ 16 16 10 Ki))&&(a7 J6 16 16 10 Kk)))&&((((a7 CH 16 16 8 Kl)&&(a7 JZ tL tM 10 Ko))&&(a7 Kr 528 528 7 Ks))&&(a7 Kf 16 16 7 Ku))))&&(((((((a7 JV It 0x2739ce7394a30 11 Kv)&&(a7 C0 16 16 10 KA))&&(a7 KB 528 528 11 KD))&&(a7 Hu 528 528 11 KF))&&((((a7 C5 16 16 9 Ih)&&(a7 KH 16 16 10 KI))&&(a7 KJ 528 528 11 KL))&&(a7 KN 16 16 10 KO)))&&((((a7 Br 16 16 11 KQ)&&(a7 KS 16 16 10 KT))&&(a7 KV 528 528 11 KW))&&(a7 yO tq EY 10 KY)))&&((((a7 EU 16 16 11 Je)&&(a7 K0 528 528 10 K2))&&(a7 Hb 16 16 8 K4))&&(a7 GG tL tM 10 K5))))&&(((((((a7 K7 528 528 11 K8)&&(a7 HV 16 16 10 E8))&&(a7 uU 16 16 11 IT))&&(a7 HV 528 528 10 Lb))&&((((a7 uU 528 528 11 Lc)&&(a7 HV 16 16 10 DI))&&(a7 HV 528 528 10 Ld))&&(a7 vM 528 528 10 Lf)))&&((((a7 uU 528 528 11 Lg)&&(a7 HV 16 16 10 Lh))&&(a7 HV 528 528 10 Lj))&&(a7 uU 16 16 11 Je)))&&((((a7 Lk 528 528 7 Ll)&&(a7 uU uT 0x9ce739ce72 11 Lm))&&(a7 wg 528 528 8 Ln))&&(a7 c9 Lr 0x15ad6b5ad6949ce739ce52 14 Lq))))=true:=by decide +kernel
lemma LK:((((a7 c9 Lu 0x15ad6b5a525294ab3 14 Ls)&&(a7 c9 Lx 0x56b5ad6b5ad6b5ad2939ce739ca52 14 Lw))&&(a7 c9 GB Lz 14 Ly))&&((a7 c9 GB Lz 14 LA)&&(a7 c9 LC 0x2b5ad6b5ad6b5ad6b494a5294a52 14 LB)))=true:=by decide +kernel
lemma LL:((((((((((X (Y 0x656604481) sE sE sJ sF)&&(X (Y 0x6d965655360a489284241180) sN sE sO sF))&&(X (Y 0x8e28de8dd8dc8db6d98967d57937522472851c4241180) sU sP sJ sO))&&(X (Y 0x5924ca286544241100) sY sV sZ sF))&&((((X (Y 0x8dd8db7198978957ca7495c75454c4143581) s7 s3 sJ sZ)&&(X (Y 0x8df8dd8dc7db7996586577967556055c4143481) tb s8 sJ sF))&&(X (Y 0x6d86d46d3609508687206603501200) tc sV a3 a3))&&(X (Y 0x71871671555469355254a6094885874c6503281200) td sV a3 a3)))&&((((X (Y 0x6d9553284241180) sN sE a3 a3)&&(X (Y 0x89f89b7da6d97986d67956545536124ca609488604481180) ti te a3 a3))&&(X (Y 0x4c6241540) sV sV ts sF))&&(X (Y 0x5545132482075461c31c20814c0) tu sV ts sF)))&&((((X (Y 0x89f7dc89a7197168958127c97086876461c45834c2100) tz tv tA ts)&&(X (Y 0x8a081f71a7198968157d379270a6896476061c4283282241180) tF tB tA sF))&&(X (Y 0x8a081f89b6d98187168156946136d27ca7896484c6) tG te a3 a3))&&(X (Y 0x799893712504801680) tH tH sJ tA)))&&(((((((X (Y 0x6d95530c1) tS sE sF sF)&&(X (Y 0x592286100) sY sV sF sF))&&(X (Y 0x6c3641600) tV sV sF sF))&&(X (Y 0x8e07de8dd8dc81b75a7d96577d67955d474a6895c7506605144183182481) uB tX sJ sF))&&((((X (Y 0x71a69969671569258a6494885861c42834c2100) uC tv uD ts)&&(X (Y 0x71b69851254a5894884c7206) uE sP uD sF))&&(X (Y 0x8e28e081f8dd89c8db89a7d96577568955d45d380a7c97485c7685504143502201) uJ uF sJ uD))&&(X (Y 0x8a089f81e8968955534d28097c87875864c4103502481540) uK tv sJ ts)))&&((((X (Y 0x75c6996576965ca507606605184182481) uL tQ sJ sF)&&(X (Y 0x7de8db8197d86577955c9507606605183182481) uM tN sJ sF))&&(X (Y 0x8e081f8dd8db71989789580a7c97485c75454c4143502581) uJ uF tA uD))&&(X (Y 0x71871671555469361248a609488587503281200) td sV vm sF)))&&((((vn.all (fun a=>vm.contains a))&&(X (Y 0x8a089e89c89b81a6987968155546d260a789488606) vp te vq vn))&&(vr.all (fun a=>sO.contains a)))&&(X (Y 0x71b69854a589488506) te te vq vr))))&&(((((((X (Y 0x79b895712) vs vs sZ sF)&&(vq.all (fun a=>sZ.contains a)))&&(X (Y 0x284243180) vz vv vq vq))&&(X (Y 0x89e89c8597985535920c1100) vA sE sF sF))&&((((X (Y 0x85e79c71b81a898796615792804683500) vC vv sZ sF)&&(X (Y 0x81f8dd79c85b81a8198985135922862c5184243201280) vM vH vN vq))&&(X (Y 0x6156494c66c3641600) tV sV ts sF))&&(X (Y 0x6d9553284241180) sN sE sF sF)))&&((((vO.all (fun a=>ts.contains a))&&(vO.all (fun a=>sF.contains a)))&&(X (Y 0x75c71b6da6996d86d76566156545536d254b4ca6c92486471c64c56431c2) vR sP vS vO))&&(X (Y 0x8e185f8dc85b7d96176566156535524cb6ca6492465456c3241) vT sP vS vO)))&&((((vU.all (fun a=>sO.contains a))&&(X (Y 0x75c71b6985d651254b2ca5894884c7206) vV sP vS vU))&&(X (Y 0x8e18dc85b8197d85d651351254a5894c74865455834c2481) vW sP vS vU))&&(X (Y 0x85d81769588b7095887c51c46434c2) v7 vX wc vS))))&&(((((((X (Y 0x89e89c89b7da6997987167956545924ca689506684201500) ti te vq vr)&&(X (Y 0x6d96565536044830c1) tS sE sO sF))&&(X (Y 0x89e89c8597986565536526044830c1600) vA sE sO sF))&&(X (Y 0x85c7966157c46434c0) wd vv we sO))&&((((X (Y 0x88a8497c7) wf s3 sZ sZ)&&(vq.all (fun a=>we.contains a)))&&(X (Y 0x85c7966157c46434c0) wg wg wl vq))&&(wp.all (fun a=>sJ.contains a))))&&((((X (Y 0x8a089e79c79a89969865661481371278a6875061c4182081280) wq tQ wr wp)&&(X (Y 0x71871671555469355254a6094885874c6503281200) td sV uD sF))&&(X (Y 0x71b6d96985535124ca589488284241200) wt sE uD sF))&&(wu.all (fun a=>uD.contains a))))&&((((X (Y 0x8a081f89b6d98187168156946136d27ca7896484c6) tG te wr wu)&&(X (Y 0x6d86155546d3609248687546603501200) tc sV ts sF))&&(ww.all (fun a=>ts.contains a)))&&(X (Y 0x89e89c89b7da6997987167956545924ca689506684201500) ti te wr ww))))=true:=by decide +kernel
lemma LM:((((((((((X (Y 0x51354f50e4cd2431c2201) wz wy vm sJ)&&(wA.all (fun a=>vm.contains a)))&&(X (Y 0x89f7d68957945938128097c87875865041034c2481540) uK tv wr wA))&&(wr.all (fun a=>tA.contains a)))&&((((wE.all (fun a=>sF.contains a))&&(X (Y 0x75c5d6144) wF s8 wE wE))&&(X (Y 0x75c5d6144) wF s8 wG wG))&&(wI.all (fun a=>sJ.contains a))))&&((((X (Y 0x7de85c7d66157846434c0) wJ s8 wK wI)&&(X (Y 0x8e17de8dc85b7d97985d65451445834814c0) wL s8 wM sF))&&(X (Y 0x75c6575d6605144481) wN sE sJ sF))&&(X (Y 0x75c6d95d65531440c1) wO sE sF sF)))&&((((X (Y 0x7de85d8db7996584d25455c3481040) wU wP wM sF)&&(X (Y 0x7de85c7d97985955845834814c0) wV sE wM sF))&&(X (Y 0x75c5d6144) wF s8 a3 a3))&&(X (Y 0x75c5d6144) wN sE a3 a3)))&&(((((((X (Y 0x75c6d95d65531440c1) wO sE a3 a3)&&(wM.all (fun a=>a==b8||wE.contains a)))&&(wM.all (fun a=>a==b9||wG.contains a)))&&(wM.all (fun a=>a==cP||wK.contains a)))&&((((wM.all (fun a=>a==cV||xC.contains a))&&(xC.all (fun a=>wM.contains a)))&&(xC.all (fun a=>sJ.contains a)))&&(X (Y 0x6c3641600) tN tN xI xG)))&&((((X (Y 0x75c5d62ca144) xJ tX sF sF)&&(X (Y 0x85f85d7dc71b7997987976167557535cb2ca6494c71c67435c12c0) xQ xN xR xO))&&(X (Y 0x8db6577d5605783481) wW wW ts wM))&&(X (Y 0x85d7976157c56434c0) wW wW sJ wM)))&&((((X (Y 0x7de85c7db6d97987d67955536d27846c1540) xS sE we sF)&&(X (Y 0x7de85c7d661578a6494c6) xU sP we sO))&&(X (Y 0x6c3641600) tV sV a3 a3))&&(X (Y 0x592286100) sY sV a3 a3))))&&(((((((X (Y 0x6d95530c1) tS sE a3 a3)&&(X (Y 0x75c5d62ca144) xJ tX a3 a3))&&(X (Y 0x8df8de8dd8dc7d67937522ca144) yC tQ a3 a3))&&(X (Y 0x8e185f8dc85b7d96176566156535524cb6ca6492465456c3241) vT sP a3 a3))&&((((X (Y 0x75c5d62ca144) yH s3 a3 a3)&&(X (Y 0x75c5d62ca144) yN tQ a3 a3))&&(we.all (fun a=>a==a6||wG.contains a)))&&(wG.all (fun a=>wM.contains a))))&&((((we.all (fun a=>a==a8||xI.contains a))&&(we.all (fun a=>a==b8||yT.contains a)))&&(yT.all (fun a=>sF.contains a)))&&(we.all (fun a=>a==cP||xR.contains a))))&&((((we.all (fun a=>a==cU||ww.contains a))&&(we.all (fun a=>a==cV||yW.contains a)))&&(yW.all (fun a=>sJ.contains a)))&&(X (Y 0x8db81a6577d580b689507605783182481) yY yO yZ we))))&&(((((((X (Y 0x8e28e18dc89b85a7d85d44d254a509588486545504583481) y3 te y4 vr)&&(X (Y 0x89f81e8dd79c85b7da7196985945935122471c62c51842431c2) y5 xV tA we))&&(X (Y 0x85e79c71b81a898796615792804683500) vC vv tA sO))&&(X (Y 0x75c6d96575d65536051444830c1) wO sE sO sF))&&((((X (Y 0x81e8db7da6997d8697655605783482481040) zA wP y4 vr)&&(X (Y 0x8e081f8dd7dc8db89a7d965775689575475380a7c97476845c3501) zB s3 tA sZ))&&(X (Y 0x8e28a089f8d78968d58928097c85c75865454c4143502481100) zC tv yZ sO))&&(y4.all (fun a=>a==cV||zD.contains a))))&&((((zD.all (fun a=>sJ.contains a))&&(y4.all (fun a=>a==a6||zE.contains a)))&&(zE.all (fun a=>tA.contains a)))&&(y4.all (fun a=>a==b8||zG.contains a))))&&((((zG.all (fun a=>tA.contains a))&&(y4.all (fun a=>a==b9||zH.contains a)))&&(zH.all (fun a=>tA.contains a)))&&(y4.all (fun a=>a==cU||zI.contains a)))))=true:=by decide +kernel
lemma LN:((((((((((zI.all (fun a=>vN.contains a))&&(y4.all (fun a=>a==cW||zK.contains a)))&&(zK.all (fun a=>wc.contains a)))&&(y4.all (fun a=>a==cX||zM.contains a)))&&((((zM.all (fun a=>wl.contains a))&&(y4.all (fun a=>a==cY||zN.contains a)))&&(zN.all (fun a=>wr.contains a)))&&(y4.all (fun a=>yZ.contains a))))&&((((y4.all (fun a=>tA.contains a))&&(X (Y 0x8dd79c85b7da8198985135922072862c52842432021c1180) zP uU vm sJ))&&(X (Y 0x5132072431c2081180) tu sV sF sF))&&(X (Y 0x71a71865671555461359254a6894885074c6643602581280) zS tv uD sF)))&&((((X (Y 0x81d8dc81b7da7d97d86577565d561461361260b68a509488207206685502201) zY zT sJ uD)&&(X (Y 0x8e181f81e8dd75b79a8197d88176955134d27cb6494c84c71c6785603482181) Ai vX uD sJ))&&(X (Y 0x8db7986577d568b809507486785603482181) Ai vX sF sJ))&&(X (Y 0x75c5d66952ca7095881c51446434c2) Aj uF yZ uD)))&&(((((((X (Y 0x8e081f8dc85b81a7d95d66955134cb2ca6495884c7285144703102581) Ak uF yZ uD)&&(X (Y 0x8e181f81e8dd75b79a8197d88176955134d27cb6494c84c71c6785603482181) Ai vX we yZ))&&(X (Y 0x8dd79c7da8198985135922072862c52842021c1180) Am uN ww wr))&&(X (Y 0x8e181f81e8dd75b79a8197d88176955134d27cb6494c84c71c6785603482181) Ai vX yW vS))&&((((X (Y 0x81f8dd79c85b7da6998985135922862c5284243201180) vH vM vr wl)&&(An.all (fun a=>ts.contains a)))&&(X (Y 0x5d65922ca286144100) Ao tB Ap An))&&(X (Y 0x75c5d62ca) Aq sP vU vU)))&&((((X (Y 0x85d7976157cb6494c6) xV xV sO we)&&(X (Y 0x75c6d96575d655360b4892c4241180) Ar sE sO sF))&&(X (Y 0x85c7db7996d865661554a6494c66c3241540) As sP a3 a3))&&(sO.all (fun a=>a==cU||An.contains a))))&&((((sO.all (fun a=>a==cV||At.contains a))&&(At.all (fun a=>sJ.contains a)))&&(sO.all (fun a=>a==cZ||Ap.contains a)))&&(sO.all (fun a=>a==a6||Av.contains a)))))&&(((((((Av.all (fun a=>wM.contains a))&&(sO.all (fun a=>a==a8||vU.contains a)))&&(sO.all (fun a=>a==b8||Ax.contains a)))&&(Ax.all (fun a=>sF.contains a)))&&((((X (Y 0x8e18a081f89e85d7dc85b7da7998186577167d569469371260b48a789488687686585503281200) AA yO we sO)&&(X (Y 0x8e07de79d8dc81b75a7d97987977d67955d45534d254b74a6095885074c65c44832c2181) AB uF we uD))&&(X (Y 0x75c71b6985d654b2ca589488506) AC te AD vr))&&(X (Y 0x75c5d62ca144) yH s3 yZ sZ)))&&((((X (Y 0x81e8db81a6577d569480b789687605503481) AF yI we yZ)&&(X (Y 0x8e181f81e85d85b7da7d97d869765561260b7894882452031c0) AG wP AD vr))&&(X (Y 0x75a69969775554b6894884c75066436025c12c0) AH tv AD Av))&&(AD.all (fun a=>a==cW||AI.contains a))))&&((((AI.all (fun a=>vm.contains a))&&(AD.all (fun a=>a==a8||AJ.contains a)))&&(AJ.all (fun a=>uD.contains a)))&&(AD.all (fun a=>a==b8||AN.contains a)))))&&(((((((AN.all (fun a=>sF.contains a))&&(AD.all (fun a=>a==cP||zH.contains a)))&&(zH.all (fun a=>we.contains a)))&&(AD.all (fun a=>a==cU||AO.contains a)))&&((((AO.all (fun a=>ww.contains a))&&(AD.all (fun a=>a==cV||AQ.contains a)))&&(AQ.all (fun a=>yW.contains a)))&&(AD.all (fun a=>a==cX||AS.contains a))))&&((((AS.all (fun a=>vr.contains a))&&(AD.all (fun a=>a==cY||AU.contains a)))&&(AU.all (fun a=>vq.contains a)))&&(AD.all (fun a=>we.contains a))))&&((((X (Y 0x6da71070e70d40a6892886c7683402281) AX wy AW AW)&&(X (Y 0x86081f85e85c7db81a7997d881038d40c7ca609788307786784603302181) Bc A6 AW AW))&&(X (Y 0x8e07de79d8dc81b75a7d97987d77947937d27917d078f40e38d34c74a6095c85074c4483442301) Bd A6 AW AW))&&(X (Y 0x71965861671361270f64e60d3ca5894c8387346483282181) Be wy uD AW))))=true:=by decide +kernel
lemma LO:((((((((((X (Y 0x8df8de8dd8dc7d679375244a347306144) Bg tQ AW uD)&&(X (Y 0x81e8dd85b7da79969838d38c2c52432011c0) Bj Bh AW AW))&&(X (Y 0x75c5d64502ca) Bm Bk a3 a3))&&(X (Y 0x75c6d95d655330b44a2c93c72463042c1240) Bn tQ AW uD))&&((((X (Y 0x85c7db7996d87d67956d355278f54d6cc78a6c75463c4341300) Bo tQ AW uD)&&(X (Y 0x81f7dd8dc75a6998187d675369238d34b44a2c82073863442c1200) Bp tQ AW uD))&&(X (Y 0x8e08dc81b7da7d97577d47d37517d074f40e38d64a5c95084c4443342) Bq AY AW AW))&&(X (Y 0x89e8dd79c85b7da81971851359238d40c2482062c51842431c2201) Bw Br AW AW)))&&((((X (Y 0x85d8db7997d85d54d244f34c5c55434c1480) Bx Bh AW AW)&&(X (Y 0x6d955340a3c73060c1) By tQ AW uD))&&(X (Y 0x8e17de8dc85b7d97985d645040f34c5451445834814c0) BB Bz AW AW))&&(X (Y 0x75c6d95d655344a3c73061440c1) BC tQ AW uD)))&&((((X (Y 0x7de85d8db7996584d244f34c5455c3481040) BF BD AW AW)&&(X (Y 0x75c5d644a347306144) BG tQ AW uD))&&(X (Y 0x89f81e8dd79c85b7da71969859459351240e40d38c2892482c5283241200) BL BH AW AW))&&(X (Y 0x8a18dc8998585d65d55d355240f44a4073c61441431410c0) BM tQ AW uD)))&&(((((((X (Y 0x8a185e89a69884e38c78a609308080) BN AY AW AW)&&(X (Y 0x7586d77556d275174f74e6cd34c6095c8547483442301) BO wy AW AW))&&(X (Y 0x89e8dd89c7988d17908cf88e78d38c749708607443402301) BP wy AW AW))&&(X (Y 0x2c5284243180) BU BQ AW AW))&&((((X (Y 0x75c4502ca144) BV A6 AW AW)&&(X (Y 0x81f8dc85b81a7d945038d2ca2851442431c2201) BW A6 AW AW))&&(X (Y 0x81e69838c080) BX Bh AW AW))&&(X (Y 0x8dc85b7da45038d2ca207285144243202201) BY AY AW AW)))&&((((X (Y 0x81f8dd85b7da69938d2072c52431c2081) B7 BZ AW AW)&&(Cd.all (fun a=>wM.contains a)))&&(X (Y 0x71a71671471070f38d34c6896486075865034c2481400) Cf Cc Cg Cd))&&(X (Y 0x71a69659461365271070f38c6896486075865034c2481400) Cf Cc Ch Cd)))&&((((X (Y 0x81e79a7998188156946537927cf3ce3cd3cc789687646603501380) Ck Ci Cl Cd)&&(X (Y 0x7186134d270f64e60d3ca5894c8347386483282181) Be wy sJ sJ))&&(Cm.all (fun a=>sJ.contains a)))&&(X (Y 0x71661365289078d7cc88a7c7786404341300) Cn tQ Co Cm))))&&(((((((X (Y 0x8a089e79c79a89969865661481371269050e78c78a687506404381300) Cp tQ Cq Cm)&&(X (Y 0x8e081f8dd8db71989789659459389188f40d80a7c97485c75845034c2441) Cr A6 AW AW))&&(X (Y 0x8a18df85d8dc71b7997d86d77566136525d14505cf34c5854c3481400) Cs Bh AW AW))&&(X (Y 0x89e89b6d98187168156946136d27cf3cd3cc78a6494c8346) Ct Bk a3 a3))&&((((X (Y 0x8e28a18e081f8de71b6da6996d76566147525d15905cf44e58d44c505483401380) Cu Bh AW AW)&&(X (Y 0x71865671365271070f64e38d34c6095884c7483402301) Cv wy AW AW))&&(X (Y 0x8e08d78968d48d18908cf88d8095c8587503442401) Cw wy AW AW))&&(AW.all (fun a=>a==b8||Cg.contains a))))&&((((AW.all (fun a=>a==b9||Ch.contains a))&&(AW.all (fun a=>a==cP||Cl.contains a)))&&(AW.all (fun a=>a==cU||Co.contains a)))&&(AW.all (fun a=>a==cY||Cq.contains a))))&&((((AW.all (fun a=>a==cV||CE.contains a))&&(CE.all (fun a=>AW.contains a)))&&(X (Y 0x40a347306) CK tQ a3 a3))&&(X (Y 0x8a18608dc89b8598185d65d45d351245044e44d38c2ca2882c72062851842431c2141080) CN CL a3 a3))))&&(((((((X (Y 0x65668a507604182481) CO tQ a3 a3)&&(X (Y 0x71a69971569365260f48d48c30a3494883473061c44c34c2340) CP Ci a3 a3))&&(X (Y 0x71a7197156936524ca2894885472061c4103182241080) CQ sV a3 a3))&&(X (Y 0x71555469355261060f58e58d34c54a5094884074c6383281200) CZ Ci a3 a3))&&((((X (Y 0x89f8dc89a8197d85d65135d245038d44c2c62851841c2201140) C4 C0 a3 a3)&&(X (Y 0x75a6997586177555545d369269168f38d34c54b6494885074c66035c24412c0) C8 C5 yZ sO))&&(X (Y 0x75c5d6450144) Da Bz AW AW))&&(X (Y 0x75c71b7596985d351245040f44d38c54b4ca5894882c4283241200) Db Bz AW AW)))&&((((X (Y 0x5d22c6140) Dc tv yZ ts)&&(X (Y 0x75c71b6da6996d86d76566156545536d254b4ca6c92486471c64c56431c2) vR sP Dd Ax))&&(X (Y 0x81d8dc81b7da7d97d875665561460b68a509488207206685502201) De te Dd ww))&&(X (Y 0x81d8dc81b7d97d86577566955d45d35d260b50a2c9488207206) Df sP Dd ww)))&&((((X (Y 0x8e08df8178d58125cb7c95075c62c3182481140) Dh tv Dd wA)&&(X (Y 0x8dd85b7da8195132c52431c2201) vX vX Dj Dd))&&(X (Y 0x8e18a081f89e85d7dc85b7da7998186577167d569469371260b48a789488687686585503281200) AA yO yZ we))&&(X (Y 0x81f89e89c81a7d97985135921841c2201280) Dl CR wM uD))))=true:=by decide +kernel
lemma LP:((((((((((X (Y 0x79c7da8198985135921841c2201280) Dm Dm uD wM)&&(X (Y 0x71965861671361270f64e60d3ca5894c8387346483282181) Be wy ts sJ))&&(Dq.all (fun a=>ts.contains a)))&&(X (Y 0x65668a507604182481) CO tQ wG Dq))&&((((X (Y 0x65668a507604182481) CO tQ yT wI)&&(X (Y 0x81a8196588167d565459278a689647606504283282581100) Dr tB xR An))&&(X (Y 0x89f89b7da6d97986d67956545536124ca609488604481180) ti te ww wu))&&(X (Y 0x89f7dc89a7197168958127c97086876461c45834c2100) tz tv we sO)))&&((((X (Y 0x7de7d98188157946937d27c9787686643601500) Ds sV we sF)&&(X (Y 0x7de7166136528847c1780) Dt sE we sF))&&(X (Y 0x8a089e79c79a89969865661481371278a6875061c4182081280) wq tQ a3 a3))&&(X (Y 0x799893712504801680) tH tH ts we)))&&((((X (Y 0x65668a507604182481) CO tQ sF sJ)&&(X (Y 0x89f7de8968955534d27c97875864c4103481540) DD sV a3 a3))&&(X (Y 0x8a08165947d38928087c7586102100) DE zQ a3 a3))&&(X (Y 0x89f81e81c7da81969871689469359268a8082075062842021c1180) DG tH ts sF)))&&(((((((X (Y 0x81f89e89c81a7d979865661461365268a488607606504502201680) Dl CR sJ uD)&&(X (Y 0x8a089f81e8968955534d28097c87875864c4103502481540) uK tv wM sF))&&(X (Y 0x89f81e81c7da81969871689469359268a8082075062842021c1180) DG tH sJ wM))&&(X (Y 0x79c7da8198985135922072862842021c1180) DG tH we tA))&&((((X (Y 0x81e8196588167d579369264a6094884c71c6204183182481180) DM tB a3 a3)&&(X (Y 0x8a081f71a7198968157d379270a6896476061c4283282241180) tF tB a3 a3))&&(X (Y 0x89f7198957d379270f64d60c34a2893c73061c4103241180) DN Ci a3 a3))&&(X (Y 0x79c89a81889581379270f68d60c2892482071c63041033c2081340) DO Ci a3 a3)))&&((((X (Y 0x81f89e89c81a7d97985135921841c2201280) Dl CR a3 a3)&&(X (Y 0x8a089e89c89b81a6987968155546d260a789488606) vp te a3 a3))&&(X (Y 0x71a69969671569258a6494885861c42834c2100) uC tv a3 a3))&&(a3.all (fun a=>a==a6||wM.contains a))))&&((((a3.all (fun a=>a==a8||uD.contains a))&&(a3.all (fun a=>a==cU||ts.contains a)))&&(a3.all (fun a=>a==b8||sF.contains a)))&&(a3.all (fun a=>a==cV||sJ.contains a)))))&&(((((((a3.all (fun a=>a==b9||we.contains a))&&(X (Y 0x8e28de8dd8dc8db6d98967d57937522472851c4241180) sU sP a3 a3))&&(X (Y 0x8dd8db7198978957ca7495c75454c4143581) s7 s3 a3 a3))&&(X (Y 0x7de7166136521c68847c1780) DV tQ a3 a3))&&((((X (Y 0x8968955534d27cf78d58c34a2893073c64c4103481540) DW Ci a3 a3)&&(X (Y 0x75c5d62ca144) EB CR a3 a3))&&(X (Y 0x89f8dc89a8197d85d65135d22c62851841c2201140) EC CR a3 a3))&&(X (Y 0x71b6996586d66156546d34d254a6c92486471c64c46431c2) ED sP a3 a3)))&&((((X (Y 0x6d965669569354a507486604483182081) EE tQ a3 a3)&&(X (Y 0x5132072842431c2081180) EF tB a3 a3))&&(X (Y 0x8e07de8dd8dc81b7d97d679575465268b2ca509507605144483182481) EK EG a3 a3))&&(X (Y 0x8e289f8dd7dc8db7da8998988167d575465260b48a2c94881c6685504143502201040) EL EG a3 a3)))&&((((X (Y 0x81f8dd79c7da6998985135922862c5284201180) EM tj a3 a3)&&(X (Y 0x8e07de8dd8dc81b75a7d96577d67955d474a6895c7506605144183182481) uB tX a3 a3))&&(X (Y 0x8e18dc8597d85d659559355244f44a3c73464c51445834810c0) EP tQ yZ sJ))&&(X (Y 0x6965957095881c46434c2) EQ s3 a3 a3))))&&(((((((X (Y 0x8e07de79d8dc81b75a7d97987d77947937d27917d078f40e38d34c74a6095c85074c4483442301) Bd A6 a3 a3)&&(X (Y 0x75c5d6450144) ES CW a3 a3))&&(X (Y 0x75c6d95d65534503cd1440c1) ET CW a3 a3))&&(X (Y 0x89e89c85b7da798513592286184243201280) EZ te a3 a3))&&((((X (Y 0x85c7966157c46434c0) wg wg ts sF)&&(X (Y 0x284243180) vz vv sF sF))&&(X (Y 0x85c7966157ca6494c6) E9 E9 ts sF))&&(FJ.all (fun a=>ts.contains a))))&&((((X (Y 0x5132072842431c2081180) EF tB FK FJ)&&(X (Y 0x5132072842431c2081180) EF tB FL At))&&(X (Y 0x5135922071842431c2081280) EF tB FM FJ))&&(X (Y 0x61671559469351260f58d50c54a2894882074c63c4103302081340) FN Ci vm ts)))&&((((X (Y 0x6d965669569354a507486604483182081) EE tQ vm uD)&&(X (Y 0x71b6996d665565354a6c92484c46431c2) FO xK vm uD))&&(X (Y 0x5132072431c2081180) tu sV a3 a3))&&(vm.all (fun a=>a==cU||FK.contains a)))))=true:=by decide +kernel
lemma LQ:((((((((((vm.all (fun a=>a==cX||FL.contains a))&&(vm.all (fun a=>a==cY||FM.contains a)))&&(vm.all (fun a=>a==a8||vn.contains a)))&&(X (Y 0x89e8dd89c85b7da7985135922072c5184243202201280) FV FT sJ vm))&&((((X (Y 0x85c7966157c46434c0) wg wg sO we)&&(X (Y 0x85c7966157ca6494c6) E9 E9 sO we))&&(X (Y 0x89e89c85b7da798513592286184243201280) EZ te FZ wu))&&(X (Y 0x89e85c8588968557d378a6094c71c46434c0) F1 s3 a3 a3)))&&((((wM.all (fun a=>a==cU||FZ.contains a))&&(X (Y 0x5132072842431c2081180) EF tB xG xG))&&(X (Y 0x5132072842431c2081180) EF tB Ga wE))&&(X (Y 0x6c3682600) Gb Gb xI xG)))&&((((X (Y 0x5945935122872061842431c2101080) Gd sV a3 a3)&&(uD.all (fun a=>a==a6||xG.contains a)))&&(uD.all (fun a=>a==b8||Ga.contains a)))&&(uD.all (fun a=>a==b9||xI.contains a))))&&(((((((uD.all (fun a=>a==cW||vn.contains a))&&(X (Y 0x89e89c85b7da798513592207184243202201280) Gh EG wM uD))&&(X (Y 0x71b6996586d66156546d34d254a6c92486471c64c46431c2) ED sP sF ts))&&(X (Y 0x6d965669569354a507486604483182081) EE tQ sF sJ))&&((((X (Y 0x5132072842431c2081180) EF tB sF sF)&&(X (Y 0x89e89c85b7da798513592207184243202201280) Gh EG sF sF))&&(X (Y 0x85c7db7996d865661554a6494c66c3241540) As sP Gj wI))&&(X (Y 0x89e89c85b7da798513592207184243202201280) Gh EG sJ vm)))&&((((X (Y 0x89e89c85b7da798513592207184243202201280) Gh EG a3 a3)&&(X (Y 0x284243180) vz vv uD wM))&&(xG.all (fun a=>wM.contains a)))&&(Ga.all (fun a=>sF.contains a))))&&((((xI.all (fun a=>we.contains a))&&(uD.all (fun a=>a==cP||Gj.contains a)))&&(uD.all (fun a=>a==cU||Go.contains a)))&&(Go.all (fun a=>ts.contains a)))))&&(((((((uD.all (fun a=>a==cV||Cm.contains a))&&(X (Y 0x85c7db7996d865661554a6494c66c3241540) As sP sF ts))&&(X (Y 0x85c7966157c46434c0) wg wg sJ wM))&&(X (Y 0x89f8957d37927096476061c4103241180) Gu sV tA sF))&&((((X (Y 0x85c79b8986d6615712) vs vs tA sF)&&(X (Y 0x88a8497c7) Gv xK tA uD))&&(X (Y 0x85c7966157c46434c0) wg wg sZ tA))&&(X (Y 0x85f89e89c8597d861661561365248a489607606784541240) Gx tQ a3 a3)))&&((((X (Y 0x8a185e89c8997988567956134ca6494c74c6) Gy xK sZ uD)&&(X (Y 0x7de85c7d661578a6494c6) xU sP a3 a3))&&(X (Y 0x284243180) vz vv a3 a3))&&(a3.all (fun a=>a==cX||sO.contains a))))&&((((a3.all (fun a=>a==cP||tA.contains a))&&(a3.all (fun a=>a==cY||sZ.contains a)))&&(X (Y 0x75c5d62ca144) GF EG uD uD))&&(X (Y 0x8a07de8dd79c85b71a8196585945134d22881c62c5184243102201040) GK GG wM uD))))&&(((((((X (Y 0x5d62ca144) Ao tB xG xG)&&(wp.all (fun a=>sF.contains a)))&&(X (Y 0x85c7db7996d865661554a6494c66c3241540) As sP Go wp))&&(X (Y 0x75c5d62ca144) yN tQ Cm Cm))&&((((X (Y 0x8df8de8dd8dc7d67937522ca144) yC tQ uD uD)&&(X (Y 0x75c5d62ca) Aq sP a3 a3))&&(X (Y 0x75c5d62ca144) yN tQ uD uD))&&(X (Y 0x75c71b6da6996d86d76566156545536d254b4ca6c92486471c64c56431c2) vR sP a3 a3)))&&((((X (Y 0x85f85e8dd85c7db79a5945135922872062c5204243282201280) GS GQ a3 a3)&&(X (Y 0x8a185f8dc89b85a7d85d65d45134d22ca2c82871c6285184243142201040) GW EG sF sF))&&(X (Y 0x89e8dd79c85b718592100) GX wP sF sF))&&(X (Y 0x2c5284243180) G0 GY sF sF)))&&((((X (Y 0x75c5d62ca) AC te a3 a3)&&(X (Y 0x8a07de8dd79c85b71a8196585945134d22482062c5184243201) Hf Hb tA we))&&(X (Y 0x85d8db7997d85455c34814c0) wW wW tA we))&&(X (Y 0x89e85d79889779571360b4c94c77c51c46434c0) Hg yI tA yZ))))=true:=by decide +kernel
lemma LR:((((((((((X (Y 0x75c5d62ca144) GF EG a3 a3)&&(X (Y 0x81f8db6996577d55cb549507486605783182081) Hk yD a3 a3))&&(X (Y 0x8e08dc81b7997566956135d050f48d54b2ca5895884c74c63c5144403402341340) Hl CH a3 a3))&&(X (Y 0x81f8dd85b7da6995132072c52431c2081) Hm yI a3 a3))&&((((X (Y 0x86085e85c81b7995945935922881c61c42431c2281280) Hn s3 a3 a3)&&(X (Y 0x8a07de8dd79c85b71a8196585945134d22881c62c5184243102201040) GK GG a3 a3))&&(X (Y 0x8a185f8dc89b85a7d85d65d45134d2248206285184243201) y3 te a3 a3))&&(X (Y 0x81f8dd79c85b7da6998985135922072c51842431c2081280) Hq FD a3 a3)))&&((((X (Y 0x71a69969671569258a6494885861c42834c2100) uC tv we sO)&&(X (Y 0x8e08df8de8dd8dc81b75a7d96586577d679569268b74a6095072c65c44832c2181) AB uF yZ we))&&(X (Y 0x8e17de85d85b79965881769581451260b789488207206685803502201) Hs Hb yZ we))&&(X (Y 0x81f79c85b7da6998985135922071842431c2081280) Ht F5 sF sF)))&&((((X (Y 0x7186d67156d271070f70e6cd34c609588547483402301) Hy wy ts sJ)&&(Co.all (fun a=>ts.contains a)))&&(X (Y 0x85c79b89879689585240f3cc) Hz Hz Cq Co))&&(X (Y 0x8a089c71b85a8998586968136d255068f50e68a5475064043c1380) HB tQ Cq Cm)))&&(((((((X (Y 0x81f79c85b7da6998985135922071842431c2081280) Ht F5 a3 a3)&&(X (Y 0x81f81e85c71b79a8197d88166955134d27ca6494c84c71c6784603482181) HG uF ts uD))&&(X (Y 0x71a69971569365260f48d48c30a3494883473061c44c34c2340) CP Ci xG FJ))&&(X (Y 0x5534d254e34c3c94c83471c64823c1240) HH Ca sO wM))&&((((At.all (fun a=>sO.contains a))&&(X (Y 0x71a69971569365260f48d48c30a3494883473061c44c34c2340) CP Ci wG At))&&(X (Y 0x81e8196588167d579369264a6094884c71c6204183182481180) DM tB wK An))&&(X (Y 0x89f7de8958137d278f48c34a3094884c71c6304183182481180) HL Ci xC vO)))&&((((X (Y 0x8157d37922481c65435424814c0) HM sV wM sF)&&(X (Y 0x89f8957d37927096476061c4103241180) Gu sV a3 a3))&&(wM.all (fun a=>a==a8||xG.contains a)))&&(X (Y 0x819708887184602781) DP DP ts wM)))&&((((X (Y 0x5136c96486876066c3682641600) HR tv ts ts)&&(X (Y 0x85c7966157c46434c0) wd vv ts sF))&&(X (Y 0x79c85b7da8198985135921842431c2201280) Hu Hu sZ ts))&&(X (Y 0x89f89b7da6d97986d67956545536124ca609488604481180) ti te HT ww))))&&(((((((X (Y 0x89a7d97168956946938127c9708687646504583502201100) tz tv HT wA)&&(X (Y 0x8a089e79c79a89969865661481371278a6875061c4182081280) wq tQ HT Cm))&&(HT.all (fun a=>wM.contains a)))&&(X (Y 0x79c85b7da8198985135922072862842432021c1180) HY HV vr wl))&&((((X (Y 0x85e7166156d23cc) Hz Hz HZ Co)&&(X (Y 0x75c6d95d655344a3c73061440c1) BC tQ HZ Cm))&&(X (Y 0x8a18dc8998585d65d55d355240f44a4073c61441431410c0) BM tQ HZ Cm))&&(X (Y 0x284243180) vz vv sO sO)))&&((((X (Y 0x8a18dc8998586575d65d55d355260b48a4892c4281240) Ib sE sO sF)&&(X (Y 0x81f8dd79c85b7da6998985135922862c51842431c2280) If Fz Av vU))&&(X (Y 0x592286100) Ii tv sF sF))&&(X (Y 0x71b69854a5894884c7506) zT zT sF uD)))&&((((X (Y 0x65668a507604182481) CO tQ wp wp)&&(FZ.all (fun a=>ts.contains a)))&&(X (Y 0x71a71865671555461359254a6894885074c6643602581280) zS tv Ik FZ))&&(sF.all (fun a=>a==a6||wE.contains a)))))&&(((((((sF.all (fun a=>a==a8||Ga.contains a))&&(sF.all (fun a=>a==b9||yT.contains a)))&&(sF.all (fun a=>a==cV||wp.contains a)))&&(sF.all (fun a=>a==cW||Ik.contains a)))&&((((Ik.all (fun a=>sF.contains a))&&(sF.all (fun a=>a==cX||Ax.contains a)))&&(X (Y 0x75c5d62ca144) Iu Il sF sF))&&(X (Y 0x8db6577d568b809507605783182481) Iv Iv sJ sF)))&&((((X (Y 0x8e18a081f89e85d81c85b7da7997186577d551359260b50a789488287286685504803502201100) Iz Iv vm sF)&&(X (Y 0x81f8dd79c85b81a8198985135922862c5184243201280) vM vH Av vU))&&(X (Y 0x81f8156527c9507686783682641600) IC tv we ts))&&(X (Y 0x71a69671559459369248a649488587586503281200) ID sV vm sF)))&&((((X (Y 0x89e79c89a81889581379268a7092486871c6603281200) IE sV we sF)&&(X (Y 0x89f7dc89a7d98957147138127c9707686643581500) IF sV vm sF))&&(IG.all (fun a=>we.contains a)))&&(IG.all (fun a=>vm.contains a)))))=true:=by decide +kernel
lemma LS:((((((((((X (Y 0x81f79c85b7da6998985135922071842431c2081280) Ht F5 vr wl)&&(X (Y 0x81f79c85b7da699898513592286284243201180) vD wg we tA))&&(X (Y 0x71a69971569365260f48d48c30a3494883473061c44c34c2340) CP Ci xI An))&&(X (Y 0x6997988167d579369264a6095884c71c6204103102581280) DM tB xR An))&&((((X (Y 0x81f7de81a7997d88157d37926892481c6643601200) IJ sV we sF)&&(X (Y 0x8988957d37927096476061c41034c0) Gu sV ts sF))&&(X (Y 0x8a089f7de89c81a7997d88968157d37927092481c6684643601200) IK tB we sF))&&(X (Y 0x8a089f6998958137d27096876461c4103182241080) IL sV a3 a3)))&&((((ww.all (fun a=>we.contains a))&&(X (Y 0x88a8498087c7) IP uF we we))&&(X (Y 0x89f7dc89a69981689581270a7c94886477061c46834c2640) IS IQ we sO))&&(we.all (fun a=>a==cY||vq.contains a))))&&((((wG.all (fun a=>we.contains a))&&(xI.all (fun a=>uD.contains a)))&&(xR.all (fun a=>we.contains a)))&&(we.all (fun a=>a==cW||IG.contains a))))&&(((((((we.all (fun a=>a==cX||vr.contains a))&&(X (Y 0x8e08df8de8dd8dc81b75a7d96986577d679568b74a5c95076052c4143182481) Jb Il wM ts))&&(X (Y 0x8db6577d568b809507605783182481) Iv Iv ts wM))&&(X (Y 0x75c5d62ca144) Iu Il uD uD))&&((((X (Y 0x8db6577d568b809507605783182481) Iv Iv vm uD)&&(X (Y 0x8db81a6577d580b689507605783182481) yY yO tA sO))&&(X (Y 0x8db6577d568b809507605783182481) Iv Iv sO tA))&&(X (Y 0x81d8dc81b7da7d97d875665561460b68a509488207206685502201) De te a3 a3)))&&((((X (Y 0x592286100) Ii tv a3 a3)&&(X (Y 0x81f8dc85b81a7d95d65132ca2851442431c2201) Ak uF a3 a3))&&(X (Y 0x75c71b6985d651254b2ca5894884c7206) vV sP a3 a3))&&(X (Y 0x8e181f81e8dd75b79a8197d88176955134d27cb6494c84c71c6785603482181) Ai vX a3 a3)))&&((((X (Y 0x7de85d81c75b79a7d97987d779669561358b4ca6495884c71c6285284703102581280) Ji Jh a3 a3)&&(a3.all (fun a=>a==cW||vm.contains a)))&&(X (Y 0x89e8dd79c85b7da8197185135922862c51842431c2201100) Iz Iv a3 a3))&&(X (Y 0x6957095881c46434c2) uF uF sO we))))&&(((((((X (Y 0x81f89e89c85b81a7d97985135921842431c2201280) Jl Il sO sO)&&(sO.all (fun a=>a==cW||FL.contains a)))&&(FL.all (fun a=>vm.contains a)))&&(sO.all (fun a=>a==cY||xO.contains a)))&&((((xO.all (fun a=>sZ.contains a))&&(sO.all (fun a=>a==b9||vr.contains a)))&&(vr.all (fun a=>we.contains a)))&&(X (Y 0x8dd79c7da8198985135922072862c52842021c1180) Am uN vm sJ)))&&((((X (Y 0x81f7dd8dc75a6998187d675369238d34b44a2c82073863442c1200) Bp tQ Jw Cm)&&(X (Y 0x8a08dc8998185d65d45d351244e38b2ca2c84474063842c1200) Jx tQ Jw Cm))&&(X (Y 0x8e081d75c75a8d989881675369244e38b2ca2c84474063842c1200) Jy tQ Jw Cm))&&(X (Y 0x71965671565469265064f58e58c54a5094884c7406383281200) Jz Ci vm ts)))&&((((X (Y 0x71a7d96968955946538127d07cf70e70c689647586503401380) JA Ci vm ts)&&(Jw.all (fun a=>vm.contains a)))&&(X (Y 0x59534c3ca3073465441034814c0) JD HJ sJ ts))&&(X (Y 0x5132841c2201180) JE JE Ik wp))))&&(((((((X (Y 0x65668a507604182481) CO tQ Ik Cm)&&(X (Y 0x81f89e89c81a7d979865661461365268a488607606504502201680) Dl CR wA Ik))&&(X (Y 0x89e8dd89c7da81989851359238d40c2872c51c2201280) JH JB CE Jw))&&(X (Y 0x65668a507604182481) CR CR Cm Ik))&&((((X (Y 0x81f79c85b81a819898513592286184243201280) wg vD vN vq)&&(X (Y 0x79c7da8198985135922072862842021c1180) DG tH ww wr))&&(X (Y 0x81f79c85b81a81989851359238d40c) JI HC Co Cq))&&(X (Y 0x8dd79c7da8198985135922072862c52842021c1180) Am uN Go HT)))&&((((X (Y 0x81f89e89c85b81a7d97985135921842431c2201280) Jl Il wM uD)&&(X (Y 0x79c85b7da8198985135922072862842432021c1180) HY HV tA we))&&(X (Y 0x79c7da8198985135921841c2201280) Dm Dm JJ IG))&&(X (Y 0x79c7da8198985135922072862842021c1180) DG tH tA we)))&&((((X (Y 0x79c7da8198981841c2201280) DP DP tA we)&&(X (Y 0x86085e85c81b7da7995135922862842431c2201280) JK uF tA we))&&(X (Y 0x86081f85e85c7db81a7997d88165135927ca609788487786784603482181) HG uF tA we))&&(X (Y 0x89e89c85b8197985135922071842431c2081280) JL tX a3 a3))))=true:=by decide +kernel
lemma LT:((((((((((X (Y 0x81e79a8196588167d578a689507644603182481) JM IQ tA sO)&&(tA.all (fun a=>a==b8||JN.contains a)))&&(JN.all (fun a=>sF.contains a)))&&(tA.all (fun a=>a==cU||vN.contains a)))&&((((vN.all (fun a=>ts.contains a))&&(tA.all (fun a=>a==cY||wr.contains a)))&&(wr.all (fun a=>sZ.contains a)))&&(tA.all (fun a=>a==a6||wK.contains a))))&&((((wK.all (fun a=>wM.contains a))&&(tA.all (fun a=>a==a8||Gj.contains a)))&&(Gj.all (fun a=>tA.contains a)))&&(tA.all (fun a=>a==b9||xR.contains a))))&&((((tA.all (fun a=>a==cV||JJ.contains a))&&(tA.all (fun a=>a==cX||wl.contains a)))&&(X (Y 0x89e89c85b7da79851359238d40c207184243202201280) JU JS wM uD))&&(X (Y 0x85c7db7996d87d67956d355278f54d6cc78a6c75463c4341300) Bo tQ ts sJ)))&&(((((((X (Y 0x85c7966157c46434c0) wd vv sJ wM)&&(X (Y 0x8a185f85e89c85b7da79855455359240f3ce3cd3cc50a589488546504583481540) Kb Bk a3 a3))&&(X (Y 0x40a347306) CK tQ sJ sJ))&&(X (Y 0x6d955340a3c73060c1) By tQ sO sJ))&&((((X (Y 0x89e89c85979855359240c40a3c73060c1100) Ke tQ sO sJ)&&(X (Y 0x284243180) Kj Kf sO sO))&&(X (Y 0x88a8497c7) Km CH sZ sZ))&&(X (Y 0x40a347306) Kn DX a3 a3)))&&((((X (Y 0x8a185f89e89a69884e38c7ca789608307080) Kp A6 a3 a3)&&(X (Y 0x85f89e89c85a7d97985545135923ce38d40c2472862842421c1180) Kq CW a3 a3))&&(X (Y 0x85c7da79661569468f50d50c3446433024c0) Kt Kr a3 a3))&&(X (Y 0x284243180) Kj Kf a3 a3)))&&((((X (Y 0x81f79c85b7da69989851359238d40c2071842431c2081280) Kw JV a3 a3)&&(X (Y 0x75c5d64502ca144) Kx C0 a3 a3))&&(X (Y 0x86085e85c81b7da79938d40c2862842431c2201280) Ky A6 AW AW))&&(X (Y 0x8a185f89e89a69884e38c7ca789608307080) Kp A6 AW AW))))&&(((((((X (Y 0x89e89c85b81979851359238d40c286284243201180) Kz Bz AW AW)&&(X (Y 0x75c5d64502ca144) KE KB uD uD))&&(X (Y 0x81f7de8968955534d281080f3cd3cc7c97885874064c4103502481540) KG C5 wM sF))&&(X (Y 0x79c85b7da81989851359238d40c2072862842432021c1180) KM KJ uD wM))&&((((X (Y 0x75c5d64502ca) KP KN uD uD)&&(X (Y 0x59240c286100) KR C5 sF sF))&&(X (Y 0x8a08dd8db71989789581180f40d7ca7495c84475454c4143502581) KU KS wM sF))&&(X (Y 0x8dd79c7da81989851359238d40c2072862c52842021c1180) KX KV uD wM)))&&((((X (Y 0x8db81a6577d580b689507605783182481) yY yO wM ts)&&(X (Y 0x89e8dd79c85b7da81971851359238d40c2892472c52832422011c0) KZ EU uD wM))&&(X (Y 0x8e289f8dd7dc8db7da8998988167d575465260b48a2c94881c6685504143502201040) EL EG wM vm))&&(X (Y 0x75c5d62ca144) GF EG vm vm)))&&((((X (Y 0x85e85c79b81979669469359260a489488507486484203181) K3 s3 ts sZ)&&(X (Y 0x8e181e75b69854b5c9488506) Hb Hb vm ts))&&(X (Y 0x81f8db6996577d55cb549507486605783182081) Hk yD vm uD))&&(X (Y 0x8e08dc81b7997566956135d050f48d54b2ca5895884c74c63c5144403402341340) Hl CH vm sZ))))&&(((((((X (Y 0x8e189e85d81c85b79a7997d871765551260b48a789488507506685504803502201040) K6 GG wM vm)&&(X (Y 0x8dd79c85b7da8198982c51842431c2201280) K7 K7 uD wM))&&(X (Y 0x8a185f8dc89b85a8197d85d65135d245038d44c2c62851842431c2201140) K9 KB wM uD))&&(X (Y 0x89e8dd79c85b7da81971851359238d40c2482062c51842431c2201) Bw Br wM uD))&&((((X (Y 0x81f89e89c81a7d979851359238d40c1841c2201280) La C0 wM uD)&&(X (Y 0x8e081f8dd8db71989789580a7c97485c75454c4143502581) uJ uF wM sF))&&(X (Y 0x799893712504801680) tH tH vm wM))&&(X (Y 0x88a8498087c7) IP uF sF sF)))&&((((X (Y 0x85c81669588a8498087c71c46434c2) IP uF sZ uD)&&(X (Y 0x81f79c85b7da6998985135922861842431c2280) Li E9 tA we))&&(a3.all (fun a=>a==cZ||yZ.contains a)))&&(X (Y 0x8dd79c85b7da8198985135922072862c52842432021c1180) zP uU a3 a3)))&&((((h7 uU 12 14 y4)&&(h7 zP 12 14 AD))&&(h7 vX 11 14 vS))&&(Lo.all (fun a=>AW.contains a)))))=true:=by decide +kernel
lemma LU:((((((((Lo.all (fun a=>yZ.contains a))&&(h7 vX 11 14 Dd))&&(((h7 vX 11 14 Dj)&&(h7 uN 11 14 wr))&&(h7 vD 10 14 vq)))&&(((h7 Hu 12 14 Lv)&&(Lv.all (fun a=>sF.contains a)))&&(h7 HE 11 14 Cq)))&&(((h7 Hu 12 14 wu)&&(wu.all (fun a=>sZ.contains a)))&&(h7 HV 11 14 HT)))&&(((((h7 Hu 12 14 sZ)&&(h7 F5 11 14 wl))&&(((h7 HY 11 14 vr)&&(h7 Hu 12 14 Ax))&&(h7 BQ 11 14 HZ)))&&(((h7 BU 11 14 vU)&&(h7 If 11 14 Av))&&(h7 Jm 13 14 sO)))&&(((h7 Am 11 14 wc)&&(wc.all (fun a=>vm.contains a)))&&(h7 Am 11 14 IG))))&&(((((h7 Hu 12 14 Ik)&&(h7 JB 11 14 Jw))&&(((h7 Am 11 14 vn)&&(h7 Dl 10 14 wA))&&(h7 Am 11 14 vm)))&&(((h7 uN 11 14 JJ)&&(JJ.all (fun a=>sJ.contains a)))&&(h7 uN 11 14 yW)))&&(((h7 Hu 12 14 wp)&&(h7 JH 11 14 CE))&&(h7 CR 10 14 Cm))))&&((((((h7 uN 11 14 xC)&&(h7 uN 11 14 sJ))&&(h7 wg 10 14 vN))&&(((h7 DG 10 14 ww)&&(h7 Hu 12 14 vO))&&(h7 JI 10 14 Co)))&&(((h7 Am 11 14 Go)&&(h7 Hu 12 14 FZ))&&(h7 Hu 12 14 ts)))&&(((h7 Hu 12 14 tA)&&(h7 Hu 12 14 we))&&(h7 Hu 12 14 sF))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma LV:(((((((a5 sE sG sH sI 0 0 6 [] dg sF)&&(a5 sK 0x1080031 0x32c40002 sL 16 16 7 [] sM sJ))&&(a5 sP sQ sR sS 16 16 7 [] sT sO))&&(a5 sV sW sX sI 0 0 6 [] dg sF))&&((((a5 s3 s4 s5 sL 16 16 7 [] s6 sZ)&&(a5 s8 s9 ta sL 16 16 7 [] sM sF))&&(a5 sV sW sX sI 0 0 5 [] dg a3))&&(a5 sE sG sH sI 0 0 5 [] dg a3)))&&((((a5 te tf tg sS 16912 17969 7 [] th a3)&&(a5 tj tk tm tn tq tr 9 [] tp sJ))&&(a5 tv tw tx sL 528 561 8 [] ty ts))&&(a5 tB tC tD sL 16 16 7 [] tE sF)))&&((((a5 tH tI tJ tn tL tM 9 [] tK tA)&&(a5 tN tO tP sS 16 16 7 [] tE sF))&&(a5 tQ tR sH sL 16 16 7 [] sM sF))&&(a5 tT 0x1200451 0x18440208 sS 16 16 7 [] tU sF)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma LW:(((((((a5 s3 s4 s5 sL 16 16 7 [] s6 sF)&&(a5 sP sQ sR sS 16 16 7 [] tW sF))&&(a5 tX tY tZ t4 t7 uA 9 [] t6 sF))&&(a5 uF uG uH t4 528 560 9 [] uI uD))&&((((a5 uN uO uQ uR uT 0x9ce728c631 11 [] uS sJ)&&(a5 uU uV uW uX 16 16 12 [] uY sJ))&&(a5 uN uO uQ uR 528 528 10 [] uZ tA))&&(a5 te tf tg sS 16 17 8 [] vo vn)))&&((((a5 te tf tg sS 16 17 8 [] sT vr)&&(a5 vs 0x401200000 vt vu 0 0 5 [] dg sF))&&(a5 vv vw vx sL 16 18 8 [] vy vq))&&(a5 vv vw vx sL 528 561 8 [] vB sF)))&&((((a5 vD 0x405300440 vE tn tL vG 10 [] vF vq)&&(a5 vH vI vJ vK 16 16 11 [] vL vq))&&(a5 sP sQ sR sS 528 561 8 [] vQ vO))&&(a5 sP sQ sR sS 16 17 8 [] sT vU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma LX:(((((((a5 vX vY vZ v4 tL v6 11 [] v5 vS)&&(a5 vv vw vx sL 528 561 8 [] vB sO))&&(a5 wg wh wi tn tL wk 10 [] wj vq))&&(a5 vM wm wn vK 16 16 11 [] wo wl))&&((((a5 tQ tR sH sL 16 17 8 [] sM wp)&&(a5 te tf tg sS 528 561 8 [] wv wu))&&(a5 te tf tg sS 16 17 8 [] wx ww))&&(a5 wy 57476 778 sI 0 0 5 [] dg sJ)))&&((((a5 tv tw tx sL 16 18 8 [] wB wA)&&(a5 tH tI tJ tn tq tr 10 [] wC wr))&&(a5 uN uO uQ uR 16 16 11 [] wD wr))&&(a5 s8 s9 ta sL 16 17 8 [] sM wE)))&&((((a5 s8 s9 ta sL 16 18 8 [] wH wG)&&(a5 s8 s9 ta sL 16 17 8 [] sM wI))&&(a5 wP wQ wR wS 16 16 7 [] wT sF))&&(a5 s8 s9 ta sL 16 16 6 [] wH a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma LY:(((((((a5 wW wX wY wZ 16 16 9 [] xA wE)&&(a5 wW wX wY wZ 16 16 9 [b8] xA wG))&&(a5 wW wX wY wZ 16 16 9 [b9,b8] xB wK))&&(a5 wW wX wY wZ 528 593 9 [cP,b9,b8] xD xC))&&((((a5 wW wX wY wZ t7 xF 9 [cV,cP,b9,b8] xE wM)&&(a5 tN tO tP sS 16 18 8 [] xH xG))&&(a5 xK xL xM sI 0 0 4 [] dg a3))&&(a5 xN 0x280c80 0x3ac00200 sL 16 19 8 [] xP xO)))&&((((a5 wW wX wY wZ 16 17 8 [] xT we)&&(a5 xV xW xX tn 16 16 8 [] xY we))&&(a5 sP sQ sR sS 16 16 6 [] xZ a3))&&(a5 tQ tR sH sL 16 16 6 [] wH a3)))&&((((a5 tB tC tD sL 16 16 6 [] xH a3)&&(a5 s3 s4 s5 sL 16 16 6 [] x3 a3))&&(a5 tX tY tZ t4 yB 0x1294a518c631 8 [] yA a3))&&(a5 yD yE yF tn 16 16 7 [] yG a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma LZ:(((((((a5 yI yJ yK yL 528 528 7 [] yM a3)&&(a5 yO yP yQ v4 16 16 10 [] yR wG))&&(a5 yO yP yQ v4 16 17 10 [a6] yS xI))&&(a5 yO yP yQ v4 16 16 10 [a8,a6] yU yT))&&((((a5 yO yP yQ v4 16 17 10 [b8,a8,a6] yV xR)&&(a5 yO yP yQ v4 16 16 10 [cP,b8,a8,a6] yR ww))&&(a5 yO yP yQ v4 16 16 10 [cU,cP,b8,a8,a6] yR yW))&&(a5 yO yP yQ v4 uT 0x9ce529c631 10 [cV,cU,cP,b8,a8,a6] yX we)))&&((((a5 wP wQ wR wS 16 16 7 [] wT vr)&&(a5 tv tw tx sL 16 17 7 [] xH sO))&&(a5 uU uV uW uX 16 17 12 [cV] zF zE))&&(a5 uU uV uW uX 16 17 12 [a6,cV] zF zG)))&&((((a5 uU uV uW uX 16 17 12 [b8,a6,cV] zF zH)&&(a5 uU uV uW uX 16 16 12 [b9,b8,a6,cV] zJ zI))&&(a5 uU uV uW uX 16 16 12 [cU,b9,b8,a6,cV] zL zK))&&(a5 uU uV uW uX 16 16 12 [cW,cU,b9,b8,a6,cV] zJ zM)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L0:((((((a5 uU uV uW uX 16 16 12 [cX,cW,cU,b9,b8,a6,cV] uY zN)&&(a5 uU uV uW uX uT 0xa52939ce51 12 [cY,cX,cW,cU,b9,b8,a6,cV] zO y4))&&(a5 zQ 0x1800c5 0x40102 vu 0 0 5 [] dg a3))&&((((a5 tv tw tx sL 16912 18993 8 [] zR sF)&&(a5 zT zU zV zW 16912 17968 9 [] zX uD))&&(a5 vX vY vZ v4 16 16 10 [] zZ sJ))&&(a5 vX vY vZ v4 528 528 10 [] Al yZ)))&&(((a5 tB tC tD sL 16 17 8 [] tE An)&&(a5 yO yP yQ v4 16 16 10 [] yR An))&&(a5 yO yP yQ v4 16 16 10 [cU] yR At)))&&((((a5 yO yP yQ v4 16 17 10 [cV,cU] Au Ap)&&(a5 yO yP yQ v4 16 16 10 [cZ,cV,cU] yR Av))&&(a5 yO yP yQ v4 16 17 10 [a6,cZ,cV,cU] Aw vU))&&(a5 yO yP yQ v4 16 16 10 [a8,a6,cZ,cV,cU] yU Ax)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L1:(((((a5 yO yP yQ v4 Az 0x4e7394e71 10 [b8,a8,a6,cZ,cV,cU] Ay sO)&&(a5 yI yJ yK yL 16 16 8 [] AE yZ))&&(((a5 tv tw tx sL 16 17 7 [] xH Av)&&(a5 zP AK AL uX 16 17 12 [cW] AM AJ))&&(a5 zP AK AL uX 16 17 12 [a8,cW] AM AN)))&&((a5 zP AK AL uX 16 17 12 [b8,a8,cW] AM zH)&&(a5 zP AK AL uX 16 16 12 [cP,b8,a8,cW] AP AO)))&&(((a5 zP AK AL uX 16 16 12 [cU,cP,b8,a8,cW] AR AQ)&&(a5 zP AK AL uX 16 16 12 [cV,cU,cP,b8,a8,cW] AT AS))&&(a5 zP AK AL uX 16 16 12 [cX,cV,cU,cP,b8,a8,cW] AT AU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L2:((((a5 zP AK AL uX uT 0xa52739ce51 12 [cY,cX,cV,cU,cP,b8,a8,cW] AV AD)&&((a5 wy 57476 778 sI 0 0 5 [] dg AW)&&(a5 AY 0x401c414 0x18000308 sL 16 17 7 [] AZ AW)))&&((a5 A6 A7 Ba tn 16 16 8 [] Bb AW)&&(a5 tQ tR sH sL 16 17 7 [] Bf uD)))&&((a5 Bh 0x8102b021 0xa6a00000a t4 16 16 8 [] Bi AW)&&(a5 Bk 0x531d440 tg wZ 16 16 8 [] Bl a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L3:(((((((a5 Br Bs Bt Bu uT 0x9ce7394a52 11 [] Bv AW)&&(a5 Bz 0x129b011 ta tn 16 16 8 [] BA AW))&&(a5 BD 0x1229021 wR zW 16 16 8 [] BE AW))&&(a5 BH 0x812ab021 wY uR t7 BK 10 [] BJ AW))&&((((a5 BQ BR BS uR t7 0x29494a52 10 [] BT AW)&&(a5 BZ 0x8002a8a0 0xa2a00020a zW 16 16 8 [] B6 AW))&&(a5 B8 0x8402e8a4 0xb2a00030a uR t7 uA 10 [] B9 AW))&&(a5 Ca 28869 258 Cb 0 0 5 [] dg wM)))&&((((a5 Cc 61637 778 wS 16 18 8 [] Ce Cd)&&(a5 Ci Cj sX wS 16 18 8 [] xH Cd))&&(a5 tQ tR sH sL 16 18 8 [] Bf Cm))&&(a5 Cx Cy Cz v4 16 17 10 [] CA Cg)))&&((((a5 Cx Cy Cz v4 16 17 10 [b8] CA Ch)&&(a5 Cx Cy Cz v4 16 17 10 [b9,b8] CB Cl))&&(a5 Cx Cy Cz v4 16 17 10 [cP,b9,b8] CC Co))&&(a5 Cx Cy Cz v4 16 17 10 [cU,cP,b9,b8] CD Cq)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L4:(((((((a5 Cx Cy Cz v4 tL vG 10 [cY,cU,cP,b9,b8] CF CE)&&(a5 Cx Cy Cz v4 Az 0x529494631 10 [cV,cY,cU,cP,b9,b8] CG AW))&&(a5 CH CI s5 zW 16 16 7 [] CJ a3))&&(a5 CL 0x129b4d1 tZ vK 16912 18992 9 [] CM a3))&&((((a5 Ci Cj sX wS 16 16 6 [] xH a3)&&(a5 CR CS CT wZ t7 CV 8 [] CU a3))&&(a5 CW 0x5197015 sH CX 16 16 7 [] CY a3))&&(a5 C0 C1 CT C2 tL 0x94a30 9 [] C3 a3)))&&((((a5 C5 C6 tx CX 16 16 8 [] C7 sO)&&(a5 sP sQ sR sS 528 561 8 [] vQ Ax))&&(a5 sP sQ sR sS 16 17 8 [] tW ww))&&(a5 vX vY vZ v4 tL v6 11 [] Di Dd)))&&((((a5 CR CS CT wZ 16 16 9 [] Dk uD)&&(a5 Dm Dn Do vK 16 16 10 [] Dp wM))&&(a5 tQ tR sH sL 16 18 8 [] Bf Dq))&&(a5 tQ tR sH sL 16 17 8 [] sM wI)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L5:(((((((a5 tH tI tJ tn 16 16 9 [] Du wG)&&(a5 tH tI tJ tn 16 16 9 [a6] Du yT))&&(a5 tH tI tJ tn 16 16 9 [b8,a6] DA xR))&&(a5 tH tI tJ tn 16 16 9 [cP,b8,a6] DB ww))&&((((a5 tH tI tJ tn tq 0x1294a51 9 [cU,cP,b8,a6] DC we)&&(a5 tQ tR sH sL 16 16 7 [] sM sJ))&&(a5 tH tI tJ tn t7 xF 9 [] DF sF))&&(a5 Dm Dn Do vK 528 528 10 [] DH ts)))&&((((a5 Dm Dn Do vK 16 16 10 [] DI sF)&&(a5 tH tI tJ tn 16 16 9 [] DJ wM))&&(a5 Dm Dn Do vK 528 528 10 [] DK sJ))&&(a5 Dm Dn Do vK 16 16 10 [] DL we)))&&((((a5 DP DQ DR wZ tq tr 8 [] DS a3)&&(a5 tv tw tx sL 16 16 6 [] xH a3))&&(a5 Dm Dn Do vK uT 0x9ce5294631 10 [b9,cV,b8,cU,a8,a6] DT a3))&&(a5 tj tk tm tn 16912 17968 8 [] DU a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L6:(((((((a5 DX 0x4810804d1 0x52440002 yL tL tM 8 [] DY a3)&&(a5 DZ 0x481080cf1 tm v4 528 528 9 [] EA a3))&&(a5 EG EH EI tn tL tM 8 [] EJ a3))&&(a5 EN 0x485180cf5 0x972c40102 Bu uT 0x94a5294a30 11 [] EO a3))&&((((a5 A6 A7 Ba tn 16 16 7 [] ER a3)&&(a5 EU EV EW Bu tq EY 11 [] EX yZ))&&(a5 wg wh wi tn tL tM 9 [] E7 sF))&&(a5 vM wm wn vK 16 16 10 [] E8 ts)))&&((((a5 E9 Fw Fx t4 528 560 9 [] Fy sF)&&(a5 Fz FA FB v4 16 16 10 [] FC ts))&&(a5 FD FE FG FH 528 528 11 [] FI ts))&&(a5 tB tC tD sL 16 17 8 [] tE FJ)))&&((((a5 tB tC tD sL 16 18 8 [] xH At)&&(a5 Ci Cj sX wS 16 16 7 [] tE ts))&&(a5 xK xL xM sI 0 0 5 [] dg uD))&&(a5 EG EH EI tn 16 16 9 [] FP FK)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L9:(((((((a5 EG EH EI tn 16 16 9 [cU] FP FL)&&(a5 EG EH EI tn 16 16 9 [cX,cU] FP FM))&&(a5 EG EH EI tn 16 16 9 [cY,cX,cU] FQ vn))&&(a5 EG EH EI tn tq 0x139ca31 9 [a8,cY,cX,cU] FR vm))&&((((a5 FT 0x5300c75 0x38c40308 v4 16 16 10 [] FU vm)&&(a5 vM wm wn vK 16 16 10 [] FW sJ))&&(a5 FD FE FG FH 528 528 11 [] FX sJ))&&(a5 wg wh wi tn 16 16 9 [] FY we)))&&((((a5 vM wm wn vK 16 16 10 [] E8 sO)&&(a5 E9 Fw Fx t4 16 16 9 [] FY we))&&(a5 Fz FA FB v4 16 16 10 [] FC sO))&&(a5 FD FE FG FH 528 528 11 [] FI sO)))&&((((a5 vv vw vx sL 16 17 7 [] F0 wM)&&(a5 wg wh wi tn 16 16 9 [] F2 wE))&&(a5 wg wh wi tn 16 16 9 [b8] F2 wG))&&(a5 wg wh wi tn 16 16 9 [b9,b8] xB wK)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ma:(((((((a5 wg wh wi tn 16 16 9 [cP,b9,b8] F3 FZ)&&(a5 wg wh wi tn t7 CV 9 [cU,cP,b9,b8] F4 wM))&&(a5 F5 F6 F7 uR 16 16 10 [] E8 wM))&&(a5 tB tC tD sL 16 18 8 [] xH xG))&&((((a5 tB tC tD sL 16 17 8 [] tE wE)&&(a5 Gb 0x5300045 0x8040308 sL 16 18 8 [] Gc xG))&&(a5 EG EH EI tn 16 16 9 [] FP xG))&&(a5 EG EH EI tn 16 16 9 [a6] FP Ga)))&&((((a5 EG EH EI tn 16 16 9 [b8,a6] Gf xI)&&(a5 EG EH EI tn 16 16 9 [b9,b8,a6] FQ vn))&&(a5 EG EH EI tn Az 0x4e739ca52 9 [cW,b9,b8,a6] Gg uD))&&(a5 sP sQ sR sS 16 16 7 [] tW ts)))&&((((a5 EG EH EI tn tq tr 9 [] Gi sF)&&(a5 sP sQ sR sS 16 18 8 [] Bf wI))&&(a5 Gk 0x4810004d1 0x25a00020a t4 528 528 7 [] Gl a3))&&(a5 F5 F6 F7 uR 16 16 10 [] Gm xG)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mb:(((((((a5 F5 F6 F7 uR 16 16 10 [a6] Gm Ga)&&(a5 F5 F6 F7 uR 16 16 10 [b8,a6] FC xI))&&(a5 F5 F6 F7 uR 16 17 10 [b9,b8,a6] Gn Gj))&&(a5 F5 F6 F7 uR 16 16 10 [cP,b9,b8,a6] FC Go))&&((((a5 F5 F6 F7 uR 16 16 10 [cU,cP,b9,b8,a6] Gm Cm)&&(a5 F5 F6 F7 uR uT 0xa4e7294a31 10 [cV,cU,cP,b9,b8,a6] Gp uD))&&(a5 F5 F6 F7 uR 528 528 10 [] Gq ts))&&(a5 F5 F6 F7 uR yB 0x139ce728c631 11 [] Gr sF)))&&((((a5 F5 F6 F7 uR 528 528 10 [] Gs sJ)&&(a5 F5 F6 F7 uR 16 16 10 [] E8 we))&&(a5 F5 F6 F7 uR 528 528 10 [] Gq sO))&&(a5 wg wh wi tn tq 0x139ce51 9 [] Gw tA)))&&((((a5 F5 F6 F7 uR 16 16 10 [] E8 tA)&&(a5 F5 F6 F7 uR uT 0xa4e739ce30 10 [] Gz sZ))&&(a5 vv vw vx sL 16 16 6 [] F0 a3))&&(a5 F5 F6 F7 uR GB 0x9ce739ce739ca51 10 [cY,cP,cX,b9,cV,b8,cU,a8,a6] GA a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mc:(((((((a5 FD FE FG FH 16 16 11 [] GE sZ)&&(a5 yO yP yQ v4 16 16 10 [] yR wM))&&(a5 GG GH GI v4 16 16 10 [] GJ uD))&&(a5 FD FE FG FH 528 528 11 [] GM wM))&&((((a5 sP sQ sR sS 528 593 8 [] GN wp)&&(a5 yD yE yF tn 16 16 8 [] GO uD))&&(a5 xV xW xX tn 16 17 8 [] GP uD))&&(a5 GQ 0x4300c34 0x38c00308 t4 528 528 7 [] GR a3)))&&((((a5 yO yP yQ v4 16 17 10 [] Au xG)&&(a5 yO yP yQ v4 16 16 10 [a6] yU Ga))&&(a5 yO yP yQ v4 16 17 10 [b8,a6] yS xI))&&(a5 yO yP yQ v4 16 17 10 [b9,b8,a6] Gn Gj)))&&((((a5 yO yP yQ v4 16 17 10 [cP,b9,b8,a6] Gn Go)&&(a5 yO yP yQ v4 16 17 10 [cU,cP,b9,b8,a6] GT Cm))&&(a5 yO yP yQ v4 uT 0x9ce7294631 10 [cV,cU,cP,b9,b8,a6] GU uD))&&(a5 FD FE FG FH 528 528 11 [] GV uD)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Md:(((((((a5 GY 0x401200031 BS wZ 16912 18992 9 [] GZ sF)&&(a5 FD FE FG FH t7 0x27294a50 12 [] G1 sF))&&(a5 vM wm wn vK Az 0x52939c631 10 [] G2 we))&&(a5 FD FE FG FH 16 16 11 [] Ha we))&&((((a5 Hb Hc Hd wZ 16 16 8 [] He we)&&(a5 vM wm wn vK tq 0x118c630 10 [] Hh tA))&&(a5 FD FE FG FH 16 16 11 [] Ha tA))&&(a5 wW wX wY wZ 16 16 7 [] Hi a3)))&&((((a5 yO yP yQ v4 tL tM 9 [] Hj a3)&&(a5 GG GH GI v4 t7 0x2518c630 9 [] Ho a3))&&(a5 FD FE FG FH t7 0x27294630 11 [cP,b9,b8,a8,a6,cY,cX,cV,cU] Hp a3))&&(a5 uF uG uH t4 16 16 8 [] Hr we)))&&((((a5 Hu Hv Hw FH 528 528 12 [] Hx sF)&&(a5 Hz 0x401219000 vt sS 16 18 8 [] HA Co))&&(a5 HC 0x40531d000 0x358440000 tn 16912 17969 10 [] HD Cq))&&(a5 HE 0x40531d440 vE v4 16 16 11 [] HF Cq)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Me:(((((((a5 Ci Cj sX wS 16 17 8 [] tE FJ)&&(a5 Ci Cj sX wS 16 18 8 [] HI At))&&(a5 HJ 0x28b001 0x4000a vu 0 0 5 [] dg ts))&&(a5 Ci Cj sX wS 528 593 8 [] HK vO))&&((((a5 DP DQ DR wZ 16 16 9 [] HN xG)&&(a5 DP DQ DR wZ 16 16 9 [a8] HN wG))&&(a5 DP DQ DR wZ 16 16 9 [b9,a8] HO wK))&&(a5 DP DQ DR wZ 16 16 9 [cP,b9,a8] HP xC)))&&((((a5 DP DQ DR wZ t7 0x27394a52 9 [cV,cP,b9,a8] HQ wM)&&(a5 Hu Hv Hw FH uT 0x9ce7394a51 12 [] HS ts))&&(a5 tH tI tJ tn tL vG 10 [] HU HT))&&(a5 HV HW HX uR 16 16 11 [] wD HT)))&&((((a5 F5 F6 F7 uR 16 16 11 [] wo wl)&&(a5 HV HW HX uR 16 16 11 [] wo wl))&&(a5 BQ BR BS uR 16912 19026 11 [] Ia HZ))&&(a5 G0 0x401200c40 Ic wZ tL 0x9ce71 10 [] Id vU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mf:(((((((a5 BU 0x401239c40 Ic uR 16 16 11 [] Ie vU)&&(a5 Fz FA FB v4 16 16 11 [] Ie vU))&&(a5 Ig 0x53800c5 0xa04030a tn 16 16 9 [] Ih sF))&&(a5 uF uG uH t4 16 16 9 [] Ij sF))&&((((a5 tv tw tx sL 16 17 8 [] tE FZ)&&(a5 tv tw tx sL 528 561 8 [] ty Ax))&&(a5 Il Im In v4 16 17 11 [] Io wE))&&(a5 Il Im In v4 16 17 11 [a6] Io Ga)))&&((((a5 Il Im In v4 16 17 11 [a8,a6] Io yT)&&(a5 Il Im In v4 tq 0x1294631 11 [b9,a8,a6] Ip wp))&&(a5 Il Im In v4 tL wk 11 [cV,b9,a8,a6] Iq Ik))&&(a5 Il Im In v4 tq 0x128c631 11 [cW,cV,b9,a8,a6] Ir Ax)))&&((((a5 Il Im In v4 It 0x2739ce7294631 11 [cX,cW,cV,b9,a8,a6] Is sF)&&(a5 Iv Iw Ix FH 16 16 12 [] Iy sF))&&(a5 vH vI vJ vK 16 16 11 [] Ie vU))&&(a5 HV HW HX uR 528 528 10 [] IA we)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mg:((((((a5 Il Im In v4 528 528 10 [] IB uD)&&(a5 DG 0x4851804c0 0x152440100 tn tq 0x139ce71 10 [] IH IG))&&(a5 Dm Dn Do vK 16 16 11 [] II IG))&&((((a5 Ci Cj sX wS 16 17 8 [] tE An)&&(a5 DP DQ DR wZ 16 16 9 [] HN wG))&&(a5 DP DQ DR wZ 16 16 9 [a6] HN xI))&&(a5 DP DQ DR wZ 16 16 9 [a8,a6] HO xR)))&&((((a5 DP DQ DR wZ 528 594 9 [cP,a8,a6] IM ww)&&(a5 DP DQ DR wZ Az 0x4e7394a51 9 [cU,cP,a8,a6] IN we))&&(a5 IQ 0x3804d5 0x44030a yL 16 16 8 [] C7 sO))&&(a5 Hu Hv Hw FH 16 17 12 [cY,cU,b8] IT wG)))&&((((a5 Hu Hv Hw FH 16 17 12 [a6,cY,cU,b8] IU xI)&&(a5 Hu Hv Hw FH 16 17 12 [a8,a6,cY,cU,b8] IT xR))&&(a5 Hu Hv Hw FH 16 16 12 [cP,a8,a6,cY,cU,b8] IV IG))&&(a5 Hu Hv Hw FH 16 16 12 [cW,cP,a8,a6,cY,cU,b8] IW vr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mh:(((((a5 Hu Hv Hw FH IY IZ 12 [cX,cW,cP,a8,a6,cY,cU,b8] IX we)&&(a5 zT zU zV zW 16 16 9 [] I9 ts))&&(((a5 Il Im In v4 528 560 10 [] Ja ts)&&(a5 Iv Iw Ix FH 528 528 11 [] Jc wM))&&(a5 Iv Iw Ix FH 16 16 11 [] Jd uD)))&&((a5 Iv Iw Ix FH 16 16 11 [] AM we)&&(a5 Iv Iw Ix FH 16 16 11 [] Je tA)))&&(((a5 uF uG uH t4 16 16 7 [] Jf a3)&&(a5 vX vY vZ v4 t7 BK 9 [] Jg a3))&&(a5 Jh 0x280cb0 0x3ac0020a tn 16 16 7 [] CJ a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mi:(((((a5 Iv Iw Ix FH GB 0x9ce739ca5294631 11 [cX,b9,cW,b8,cV,a8,cU,a6] Jj a3)&&(a5 Il Im In v4 tq 0x1394a51 10 [] Jk sO))&&(((a5 Jm Jn Jo Jp 16 16 13 [] Jq An)&&(a5 Jm Jn Jo Jp 16 16 13 [cU] Jr At))&&(a5 Jm Jn Jo Jp 16 16 13 [cV,cU] Js FL)))&&(((a5 Jm Jn Jo Jp 16 16 13 [cW,cV,cU] Jq xO)&&(a5 Jm Jn Jo Jp 16 17 13 [cY,cW,cV,cU] Jt Ap))&&(a5 Jm Jn Jo Jp 16 17 13 [cZ,cY,cW,cV,cU] zJ Av)))&&(((a5 Jm Jn Jo Jp 16 17 13 [a6,cZ,cY,cW,cV,cU] Ju vU)&&(a5 Jm Jn Jo Jp 16 16 13 [a8,a6,cZ,cY,cW,cV,cU] Jq Ax))&&(a5 Jm Jn Jo Jp 16 16 13 [b8,a8,a6,cZ,cY,cW,cV,cU] Jq vr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mj:(((((a5 Jm Jn Jo Jp t7 0x29494a51 13 [b9,b8,a8,a6,cZ,cY,cW,cV,cU] Jv sO)&&(a5 JB 0x4841b6c80 0x932c00100 vK tq 0x139ca52 11 [] JC Jw))&&((a5 JE 0x1804d5 0x440102 wS 16 18 8 [] JF wp)&&(a5 CR CS CT wZ 16912 17969 10 [] JG Ik)))&&((a5 uN uO uQ uR 16 16 11 [] wD HT)&&(a5 Hu Hv Hw FH 16 17 12 [cY,cU,b8] JO wK)))&&(((a5 Hu Hv Hw FH 16 17 12 [a6,cY,cU,b8] JP Gj)&&(a5 Hu Hv Hw FH 16 16 12 [b9,a8,a6,cY,cU,b8] IV JJ))&&(a5 Hu Hv Hw FH 16 16 12 [cV,b9,a8,a6,cY,cU,b8] JQ wl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mk:((((((a5 Hu Hv Hw FH IY IZ 12 [cX,cV,b9,a8,a6,cY,cU,b8] JR tA)&&(a5 JS 0x531d455 EI JT 16 16 10 [] FU uD))&&(a5 JV JW F7 JX 16 16 11 [] JY wM))&&((((a5 JV JW F7 JX 16 16 11 [] GE uD)&&(a5 JV JW F7 JX 16 16 12 [] JQ sF))&&(a5 JZ J0 wi v4 16 16 10 [] E8 we))&&(a5 JV JW F7 JX 16 16 11 [] J1 we)))&&(((a5 JZ J0 wi v4 16 16 10 [] E8 tA)&&(a5 JV JW F7 JX 16 16 11 [] J1 tA))&&(a5 JI J2 J3 tn 528 560 9 [] J4 ts)))&&((((a5 JZ J0 wi v4 528 528 10 [] J5 ts)&&(a5 J6 J7 Fx vK 528 528 10 [] J8 ts))&&(a5 JV JW F7 JX 528 528 11 [] J9 ts))&&(a5 JI J2 J3 tn 16 16 8 [] Ka sJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ml:(((((a5 JZ J0 wi v4 tL 0x94630 10 [] Kc sJ)&&(a5 JV JW F7 JX 528 528 11 [] Kd sJ))&&(((a5 Kf Kg vx zW 16912 17968 9 [] Kh sO)&&(a5 JZ J0 wi v4 16 16 10 [] Ki sO))&&(a5 J6 J7 Fx vK 16 16 10 [] Kk sO)))&&(((a5 JV JW F7 JX 528 528 11 [] J9 sO)&&(a5 CH CI s5 zW 16 16 8 [] Kl sZ))&&(a5 JZ J0 wi v4 tL tM 10 [] Ko sZ)))&&(((a5 JV JW F7 JX 528 528 11 [] Kd sZ)&&(a5 Kr 0x5380015 ta zW 528 528 7 [] Ks a3))&&(a5 Kf Kg vx zW 16 16 7 [] Ku a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mm:(((((((a5 JV JW F7 JX It 0x2739ce7394a30 11 [cY,cX,cV,cU,cP,b9,b8,a8,a6] Kv a3)&&(a5 C0 C1 CT C2 16 16 10 [] KA uD))&&(a5 KB 0x539f4d5 In KC 528 528 11 [] KD uD))&&(a5 Hu Hv Hw FH 528 528 11 [] KF a3))&&((((a5 C5 C6 tx CX 16 16 9 [] Ih sF)&&(a5 KH 0x485197015 tJ JT 16 16 10 [] KI wM))&&(a5 JZ J0 wi v4 16 16 10 [] E8 wM))&&(a5 KJ 0x48539f015 HX KK 528 528 11 [] KL wM)))&&((((a5 KN 0x539f4c0 zV JT 16 16 10 [] KO uD)&&(a5 Br Bs Bt Bu 16 16 11 [] KQ uD))&&(a5 KS 0x439e494 uH vK 16 16 10 [] KT sF))&&(a5 KV 0x4851b7035 uQ KK 528 528 11 [] KW wM)))&&((((a5 yO yP yQ v4 tq EY 10 [] KY ts)&&(a5 EU EV EW Bu 16 16 11 [] Je wM))&&(a5 K0 K1 0x972000102 vK 528 528 10 [] K2 wM))&&(a5 Hb Hc Hd wZ 16 16 8 [] K4 ts)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mn:(((((((a5 GG GH GI v4 tL tM 10 [] K5 vm)&&(a5 K7 K1 0xb7a00030a KC 528 528 11 [] K8 wM))&&(a5 HV HW HX uR 16 16 10 [] E8 ts))&&(a5 uU uV uW uX 16 16 11 [] IT ts))&&((((a5 HV HW HX uR 528 528 10 [] Lb wM)&&(a5 uN uO uQ uR 528 528 10 [] uZ wM))&&(a5 uU uV uW uX 528 528 11 [] Lc wM))&&(a5 HV HW HX uR 16 16 10 [] DI vm)))&&((((a5 uU uV uW uX 16 16 11 [] IT vm)&&(a5 HV HW HX uR 528 528 10 [] Ld sF))&&(a5 vM wm wn vK 528 528 10 [] Lf sF))&&(a5 uU uV uW uX 528 528 11 [] Lg sF)))&&((((a5 HV HW HX uR 16 16 10 [] E8 sO)&&(a5 uU uV uW uX 16 16 11 [] IT sO))&&(a5 uU uV uW uX 528 528 11 [] Lg we))&&(a5 HV HW HX uR 16 16 10 [] Lh sZ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mo:((((a5 uU uV uW uX 16 16 11 [] IT sZ)&&((a5 HV HW HX uR 528 528 10 [] Lj tA)&&(a5 uU uV uW uX 528 528 11 [] Lc tA)))&&((a5 uU uV uW uX 16 16 11 [] Je yZ)&&(a5 Lk 0x485000015 0x35a00000a zW 528 528 7 [] Ll a3)))&&((a5 uU uV uW uX uT 0x9ce739ce72 11 [cZ,cP,cY,b9,cX,b8,cW,a6,cV,cU] Lm a3)&&(a5 wg wh wi tn 528 528 8 [] Ln a3)))=true:=by decide +kernel
lemma dh:V sE sF 6:=d7 (a9 (G (G (G LD))) (G (G (G LF)))) a4 (G (G LV))
lemma di:V sE sJ 6:=Z (G (G (G LL))) dh
lemma dj:V sK sJ 7:=d7 (a9 (H (G (G LD))) (H (G (G LF)))) (I di a4) (H (G LV))
lemma dk:V sN sO 6:=Z (H (G (G LL))) dh
lemma dl:V sP sO 7:=d7 (a9 (F (G (G LD))) (F (G (G LF)))) (I dk a4) (F (G LV))
lemma dm:V sU sJ 7:=Z (F (G (G LL))) dl
lemma dn:V sV sF 6:=d7 (a9 (E (G (G LD))) (E (G (G LF)))) a4 (E (G LV))
lemma dp:V sY sZ 6:=Z (E (G (G LL))) dn
lemma dq:V s3 sZ 7:=d7 (a9 (G (H (G LD))) (G (H (G LF)))) (I dp a4) (G (H LV))
lemma dr:V s7 sJ 7:=Z (G (H (G LL))) dq
lemma ds:V s8 sF 7:=d7 (a9 (H (H (G LD))) (H (H (G LF)))) (I dh a4) (H (H LV))
lemma dt:V tb sJ 7:=Z (H (H (G LL))) ds
lemma du:V sV a3 5:=d7 (a9 (E (G (G LD))) (F (H (G LF)))) a4 (F (H LV))
lemma dv:V tc a3 5:=Z (F (H (G LL))) du
lemma dw:V td a3 5:=Z (E (H (G LL))) du
lemma dx:V sE a3 5:=d7 (a9 (G (G (G LD))) (E (H (G LF)))) a4 (E (H LV))
lemma dy:V sN a3 5:=Z (G (F (G LL))) dx
lemma dz:V te a3 7:=d7 (a9 (F (H (G LD))) (G (F (G LF)))) (I dv (I dw (I dy a4))) (G (F LV))
lemma dB:V ti a3 7:=Z (H (F (G LL))) dz
lemma dC:V tj sJ 9:=d7 (a9 (E (H (G LD))) (H (F (G LF)))) (I dj (I dm (I dr (I dt (I (b7 3967 dB) a4))))) (H (F LV))
lemma dD:V sV ts 6:=Z (F (F (G LL))) dn
lemma dE:V tu ts 6:=Z (E (F (G LL))) dn
lemma dF:V tv ts 8:=d7 (a9 (G (F (G LD))) (F (F (G LF)))) (I dD (I dE a4)) (F (F LV))
lemma dG:V tz tA 8:=Z (G (E (G LL))) dF
lemma dL:V tB sF 7:=d7 (a9 (H (F (G LD))) (E (F (G LF)))) (I dn a4) (E (F LV))
lemma dM:V tF tA 7:=Z (H (E (G LL))) dL
lemma dN:V tG a3 7:=Z (F (E (G LL))) dz
lemma dP:V tH tA 9:=d7 (a9 (F (F (G LD))) (G (E (G LF)))) (I dG (I dM (I (b7 4063 dB) (I (b7 4063 dN) a4)))) (G (E LV))
lemma dQ:V tH sJ 9:=Z (E (E (G LL))) dP
lemma dR:V tN sF 7:=d7 (a9 (E (F (G LD))) (H (E (G LF)))) (I dn a4) (H (E LV))
lemma dS:V tQ sF 7:=d7 (a9 (G (E (G LD))) (F (E (G LF)))) (I dh a4) (F (E LV))
lemma dT:V tS sF 6:=Z (G (G (H LL))) dh
lemma dU:V tT sF 7:=d7 (a9 (H (E (G LD))) (E (E (G LF)))) (I dT a4) (E (E LV))
lemma dV:V sY sF 6:=Z (H (G (H LL))) dn
lemma dW:V s3 sF 7:=d7 (a9 (G (H (G LD))) (G (H (G LF)))) (I dV a4) (G (G LW))
lemma dX:V tV sF 6:=Z (F (G (H LL))) dn
lemma dY:V sP sF 7:=d7 (a9 (F (G (G LD))) (G (G (H LF)))) (I dX a4) (H (G LW))
lemma d0:V tX sF 9:=d7 (a9 (F (E (G LD))) (H (G (H LF)))) (I dR (I dS (I dU (I dW (I dY (I dL a4)))))) (F (G LW))
lemma ea:V uB sJ 9:=Z (E (G (H LL))) d0
lemma eb:V uC uD 8:=Z (G (H (H LL))) dF
lemma ec:V uE uD 7:=Z (H (H (H LL))) dY
lemma ed:V uF uD 9:=d7 (a9 (E (E (G LD))) (F (G (H LF)))) (I eb (I ec a4)) (E (G LW))
lemma ee:V uJ sJ 9:=Z (F (H (H LL))) ed
lemma ef:V uK sJ 8:=Z (E (H (H LL))) dF
lemma eg:V uL sJ 7:=Z (G (F (H LL))) dS
lemma eh:V uM sJ 7:=Z (H (F (H LL))) dR
lemma ei:V uN sJ 11:=d7 (a9 (G (G (H LD))) (E (G (H LF)))) (I dC (I dQ (I ea (I ee (I ef (I eg (I eh (I dm a4)))))))) (G (H LW))
lemma ej:V uU sJ 12:=d7 (a9 (H (G (H LD))) (G (H (H LF)))) (I ei a4) (H (H LW))
lemma ek:V uJ tA 9:=Z (F (F (H LL))) ed
lemma el:V uN tA 10:=d7 (a9 (G (G (H LD))) (H (H (H LF)))) (I dP (I ek a4)) (F (H LW))
lemma em:V td vm 6:=Z (E (F (H LL))) dn
lemma en:V te vn 8:=d7 (a9 (F (H (G LD))) (F (H (H LF)))) (I (b5 (G (E (H LL))) em) a4) (E (H LW))
lemma eo:V vp vq 8:=Z (H (E (H LL))) en
lemma ep:V te vr 8:=d7 (a9 (F (H (G LD))) (E (H (H LF)))) (I (b5 (F (E (H LL))) dk) a4) (G (F LW))
lemma er:V te vq 8:=Z (E (E (H LL))) ep
lemma es:V vs sF 5:=d7 (a9 (F (G (H LD))) (G (F (H LF)))) a4 (H (F LW))
lemma et:V vs sZ 5:=Z (G (G (F LL))) es
lemma eu:V vv vq 8:=d7 (a9 (E (G (H LD))) (H (F (H LF)))) (I (b5 (H (G (F LL))) et) a4) (F (F LW))
lemma ev:V vz vq 8:=Z (F (G (F LL))) eu
lemma ew:V vA sF 6:=Z (E (G (F LL))) dh
lemma ex:V vv sF 8:=d7 (a9 (E (G (H LD))) (F (F (H LF)))) (I dT (I ew a4)) (E (F LW))
lemma ey:V vC sZ 8:=Z (G (H (F LL))) ex
lemma ez:V vD vq 10:=d7 (a9 (G (H (H LD))) (E (F (H LF)))) (I eo (I er (I ev (I (b5 (H (G (F LL))) ey) a4)))) (G (E LW))
lemma eB:V vH vq 11:=d7 (a9 (H (H (H LD))) (G (E (H LF)))) (I ez a4) (H (E LW))
lemma eC:V vM vN 11:=Z (H (H (F LL))) eB
lemma eD:V tV ts 6:=Z (F (H (F LL))) dn
lemma eE:V sN sF 6:=Z (E (H (F LL))) dh
lemma eF:V sP vO 8:=d7 (a9 (F (G (G LD))) (H (E (H LF)))) (I (b5 (G (F (F LL))) eD) (I (b5 (H (F (F LL))) eE) a4)) (F (E LW))
lemma eG:V vR vS 8:=Z (F (F (F LL))) eF
lemma eH:V vT vS 8:=Z (E (F (F LL))) eF
lemma eI:V sP vU 8:=d7 (a9 (F (G (G LD))) (F (E (H LF)))) (I (b5 (G (E (F LL))) dk) a4) (E (E LW))
lemma eJ:V vV vS 8:=Z (H (E (F LL))) eI
lemma eK:V vW vS 8:=Z (F (E (F LL))) eI
lemma eL:V vX vS 11:=d7 (a9 (F (H (H LD))) (E (E (H LF)))) (I eG (I eH (I eJ (I eK a4)))) (G (G LX))
lemma eM:V v7 wc 11:=Z (E (E (F LL))) eL
lemma eN:V ti vq 8:=Z (G (G (E LL))) ep
lemma eO:V tS sO 6:=Z (H (G (E LL))) dh
lemma eP:V vA sO 6:=Z (F (G (E LL))) dh
lemma eQ:V vv sO 8:=d7 (a9 (E (G (H LD))) (F (F (H LF)))) (I eO (I eP a4)) (H (G LX))
lemma eR:V wd we 8:=Z (E (G (E LL))) eQ
lemma eS:V wf sZ 7:=Z (G (H (E LL))) dq
lemma eT:V wg vq 10:=d7 (a9 (E (H (H LD))) (G (G (F LF)))) (I eN (I eu (I (b5 (H (H (E LL))) eR) (I (b5 (H (G (F LL))) eS) a4)))) (F (G LX))
lemma eU:V wg wl 10:=Z (F (H (E LL))) eT
lemma eV:V vM wl 11:=d7 (a9 (G (F (H LD))) (H (G (F LF)))) (I eU a4) (E (G LX))
lemma eW:V tQ wp 8:=d7 (a9 (G (E (G LD))) (F (G (F LF)))) (I (b5 (E (H (E LL))) di) a4) (G (H LX))
lemma eX:V wq wr 8:=Z (G (F (E LL))) eW
lemma eY:V td uD 6:=Z (H (F (E LL))) dn
lemma eZ:V wt uD 6:=Z (F (F (E LL))) dh
lemma fa:V te wu 8:=d7 (a9 (F (H (G LD))) (E (G (F LF)))) (I (b5 (E (F (E LL))) eY) (I (b5 (E (F (E LL))) eZ) a4)) (H (H LX))
lemma fb:V tG wr 8:=Z (G (E (E LL))) fa
lemma fc:V tc ts 6:=Z (H (E (E LL))) dn
lemma fd:V te ww 8:=d7 (a9 (F (H (G LD))) (G (H (F LF)))) (I (b5 (F (E (E LL))) fc) a4) (F (H LX))
lemma fe:V ti wr 8:=Z (E (E (E LL))) fd
lemma ff:V wy sJ 5:=d7 (a9 (H (F (H LD))) (H (H (F LF)))) a4 (E (H LX))
lemma fg:V wz vm 5:=Z (G (G (G LM))) ff
lemma fh:V tv wA 8:=d7 (a9 (G (F (G LD))) (F (H (F LF)))) (I (b5 (H (G (G LM))) fg) a4) (G (F LX))
lemma fj:V uK wr 8:=Z (F (G (G LM))) fh
lemma fk:V tH wr 10:=d7 (a9 (F (F (G LD))) (E (H (F LF)))) (I eX (I fb (I fe (I fj (I (b5 (E (G (G LM))) dG) a4))))) (H (F LX))
lemma fl:V uN wr 11:=d7 (a9 (G (G (H LD))) (G (F (F LF)))) (I fk a4) (F (F LX))
lemma fm:V s8 wE 8:=d7 (a9 (H (H (G LD))) (H (F (F LF)))) (I (b5 (G (H (G LM))) dh) a4) (E (F LX))
lemma fo:V wF wE 8:=Z (H (H (G LM))) fm
lemma fp:V s8 wG 8:=d7 (a9 (H (H (G LD))) (F (F (F LF)))) (I (b7 4078 dx) a4) (G (E LX))
lemma fq:V wF wG 8:=Z (F (H (G LM))) fp
lemma fr:V s8 wI 8:=d7 (a9 (H (H (G LD))) (H (F (F LF)))) (I (b5 (E (H (G LM))) di) a4) (H (E LX))
lemma fs:V wJ wK 8:=Z (G (F (G LM))) fr
lemma ft:V wL wM 7:=Z (H (F (G LM))) ds
lemma fu:V wN sJ 6:=Z (F (F (G LM))) dh
lemma fv:V wO sF 6:=Z (E (F (G LM))) dh
lemma fw:V wP sF 7:=d7 (a9 (F (F (H LD))) (E (F (F LF)))) (I fv a4) (F (E LX))
lemma fx:V wU wM 7:=Z (G (E (G LM))) fw
lemma fy:V wV wM 6:=Z (H (E (G LM))) dh
lemma fz:V s8 a3 6:=d7 (a9 (H (H (G LD))) (G (E (F LF)))) (I dx a4) (E (E LX))
lemma fB:V wF a3 6:=Z (F (E (G LM))) fz
lemma fC:V wN a3 5:=Z (E (E (G LM))) dx
lemma fD:V wO a3 5:=Z (G (G (H LM))) dx
lemma fE:V wW wM 9:=j8 (c7 b8 (H (G (H LM))) (c0 (a9 (E (F (H LD))) (H (E (F LF)))) (I fo a4) (G (G LY))) (c7 b9 (F (G (H LM))) (c0 (a9 (E (F (H LD))) (H (E (F LF)))) (I fq a4) (H (G LY))) (c7 cP (E (G (H LM))) (c0 (a9 (E (F (H LD))) (F (E (F LF)))) (I fs a4) (F (G LY))) (c7 cV (G (H (H LM))) (c0 (a9 (E (F (H LD))) (E (E (F LF)))) (I (b5 (H (H (H LM))) ft) (I (b5 (F (H (H LM))) fu) a4)) (E (G LY))) (c0 (a9 (E (F (H LD))) (G (G (E LF)))) (I fx (I ft (I fy (I (b7 4094 fB) (I (b7 4094 fC) (I (b7 4094 fD) a4)))))) (G (H LY)))))))
lemma fF:V tN xG 8:=d7 (a9 (E (F (G LD))) (H (G (E LF)))) (I (b7 4092 du) a4) (H (H LY))
lemma fG:V tN xI 8:=Z (E (H (H LM))) fF
lemma fH:V xJ sF 9:=Z (G (F (H LM))) d0
lemma fI:V xK a3 4:=d7 (a9 (G (E (H LD))) (F (G (E LF)))) a4 (F (H LY))
lemma fJ:V xN xO 8:=d7 (a9 (H (E (H LD))) (E (G (E LF)))) (I (b7 2559 fI) a4) (E (H LY))
lemma fK:V xQ xR 8:=Z (H (F (H LM))) fJ
lemma fL:V wW ts 9:=Z (F (F (H LM))) fE
lemma fM:V wW sJ 9:=Z (E (F (H LM))) fE
lemma fN:V xS we 6:=Z (G (E (H LM))) dh
lemma fP:V wW we 8:=d7 (a9 (E (F (H LD))) (G (H (E LF)))) (I fN a4) (G (F LY))
lemma fQ:V xU we 7:=Z (H (E (H LM))) dl
lemma fR:V xV we 8:=d7 (a9 (F (E (H LD))) (H (H (E LF)))) (I fQ a4) (H (F LY))
lemma fS:V tV a3 5:=Z (F (E (H LM))) du
lemma fT:V sP a3 6:=d7 (a9 (F (G (G LD))) (F (H (E LF)))) (I fS a4) (F (F LY))
lemma fU:V tQ a3 6:=d7 (a9 (G (E (G LD))) (E (H (E LF)))) (I dx a4) (E (F LY))
lemma fV:V tB a3 6:=d7 (a9 (H (F (G LD))) (G (F (E LF)))) (I du a4) (G (E LY))
lemma fW:V sY a3 5:=Z (E (E (H LM))) du
lemma fX:V s3 a3 6:=d7 (a9 (G (H (G LD))) (H (F (E LF)))) (I fW a4) (H (E LY))
lemma fY:V tS a3 5:=Z (G (G (F LM))) dx
lemma fZ:V tX a3 8:=d7 (a9 (F (E (G LD))) (F (F (E LF)))) (I fT (I fU (I fV (I fz (I fX (I du (I fS (I dx (I fY a4))))))))) (F (E LY))
lemma f0:V xJ a3 8:=Z (H (G (F LM))) fZ
lemma f1:V yC a3 6:=Z (F (G (F LM))) fU
lemma f2:V yD a3 7:=d7 (a9 (E (E (H LD))) (E (F (E LF)))) (I f1 a4) (E (E LY))
lemma ga:V vT a3 6:=Z (E (G (F LM))) fT
lemma gb:V yH a3 6:=Z (G (H (F LM))) fX
lemma gc:V yI a3 7:=d7 (a9 (G (G (F LD))) (G (E (E LF)))) (I ga (I gb a4)) (G (G LZ))
lemma gf:V yN a3 6:=Z (H (H (F LM))) fU
lemma gg:V yO we 10:=j8 (c7 a6 (F (H (F LM))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (E (H (F LM))) fE) a4) (H (G LZ))) (c7 a8 (G (F (F LM))) (c0 (a9 (H (G (F LD))) (F (E (E LF)))) (I fG a4) (F (G LZ))) (c7 b8 (H (F (F LM))) (c0 (a9 (H (G (F LD))) (E (E (E LF)))) (I (b5 (F (F (F LM))) fH) a4) (E (G LZ))) (c7 cP (E (F (F LM))) (c0 (a9 (H (G (F LD))) (G (G (G LG)))) (I fK a4) (G (H LZ))) (c7 cU (G (E (F LM))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (F (E (E LL))) fL) a4) (H (H LZ))) (c7 cV (H (E (F LM))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (F (E (F LM))) fM) a4) (F (H LZ))) (c0 (a9 (H (G (F LD))) (H (G (G LG)))) (I fP (I fR (I (b7 4079 f0) (I fN (I (b7 4079 f2) (I (b7 4079 gc) (I (b7 4079 gf) (I (b7 4079 f1) a4)))))))) (E (H LZ)))))))))
lemma gh:V yY yZ 10:=Z (E (E (F LM))) gg
lemma gi:V y3 y4 8:=Z (G (G (E LM))) ep
lemma gj:V y5 tA 8:=Z (H (G (E LM))) fR
lemma gk:V vC tA 8:=Z (F (G (E LM))) eQ
lemma gl:V wO sO 6:=Z (E (G (E LM))) dh
lemma gm:V wP vr 7:=d7 (a9 (F (F (H LD))) (E (F (F LF)))) (I (b5 (F (E (H LL))) gl) a4) (G (F LZ))
lemma gn:V zA y4 7:=Z (G (H (E LM))) gm
lemma gp:V zB tA 7:=Z (H (H (E LM))) dq
lemma gq:V tv sO 7:=d7 (a9 (G (F (G LD))) (F (G (G LG)))) (I (b7 3583 du) a4) (H (F LZ))
lemma gr:V zC yZ 7:=Z (F (H (E LM))) gq
lemma gu:V uU y4 12:=j8 (c7 cV (E (H (E LM))) (t5 [] (b5 (G (F (E LM))) ej)) (c7 a6 (H (F (E LM))) (c0 (a9 (H (G (H LD))) (E (G (G LG)))) (I (b5 (F (F (E LM))) el) a4) (F (F LZ))) (c7 b8 (E (F (E LM))) (c0 (a9 (H (G (H LD))) (E (G (G LG)))) (I (b5 (G (E (E LM))) el) a4) (E (F LZ))) (c7 b9 (H (E (E LM))) (c0 (a9 (H (G (H LD))) (E (G (G LG)))) (I (b5 (F (E (E LM))) el) a4) (G (E LZ))) (c7 cU (E (E (E LM))) (c0 (a9 (H (G (H LD))) (G (H (G LG)))) (I (b5 (G (G (G LN))) eC) a4) (H (E LZ))) (c7 cW (H (G (G LN))) (c0 (a9 (H (G (H LD))) (H (H (G LG)))) (I (b5 (F (G (G LN))) eM) a4) (F (E LZ))) (c7 cX (E (G (G LN))) (c0 (a9 (H (G (H LD))) (G (H (G LG)))) (I (b5 (G (H (G LN))) eV) a4) (E (E LZ))) (c7 cY (H (H (G LN))) (c0 (a9 (H (G (H LD))) (G (H (H LF)))) (I (b5 (F (H (G LN))) fl) a4) (O (O (G L0)))) (c0 (a9 (H (G (H LD))) (F (H (G LG)))) (I (b5 (E (H (G LN))) gh) (I (b5 (G (F (G LN))) ek) (I gi (I (b5 (G (F (G LN))) gj) (I (b5 (G (F (G LN))) gk) (I gn (I (b5 (G (F (G LN))) gp) (I (b5 (E (H (G LN))) gr) a4)))))))) (N (O (G L0))))))))))))
lemma gv:V zP vm 12:=Z (H (F (G LN))) ej
lemma gw:V tu sF 6:=Z (F (F (G LN))) dn
lemma gx:V zQ a3 5:=d7 (a9 (F (G (F LD))) (E (H (G LG)))) a4 (N (G L0))
lemma gy:V tv sF 8:=d7 (a9 (G (F (G LD))) (G (F (G LG)))) (I dn (I gw (I (b7 4087 gx) a4))) (G (H L0))
lemma gz:V zS uD 8:=Z (E (F (G LN))) gy
lemma gA:V zT uD 9:=d7 (a9 (E (G (F LD))) (H (F (G LG)))) (I gz (I ec (I (b7 4093 dz) a4))) (H (H L0))
lemma gB:V zY sJ 9:=Z (G (E (G LN))) gA
lemma gC:V vX sJ 10:=d7 (a9 (F (H (H LD))) (F (F (G LG)))) (I gB a4) (F (H L0))
lemma gD:V Ai uD 10:=Z (H (E (G LN))) gC
lemma gE:V Ai sF 10:=Z (F (E (G LN))) gC
lemma gF:V Aj yZ 9:=Z (E (E (G LN))) ed
lemma gG:V Ak yZ 9:=Z (G (G (H LN))) ed
lemma gH:V vX yZ 10:=d7 (a9 (F (H (H LD))) (E (F (G LG)))) (I gF (I gG a4)) (E (H L0))
lemma gI:V Ai we 10:=Z (H (G (H LN))) gH
lemma gJ:V Am ww 11:=Z (F (G (H LN))) fl
lemma gK:V Ai yW 11:=Z (E (G (H LN))) eL
lemma gL:V vH vr 11:=Z (G (H (H LN))) eV
lemma gM:V tB An 8:=d7 (a9 (H (F (G LD))) (G (E (G LG)))) (I (b5 (H (H (H LN))) dD) a4) (O (O (F L0)))
lemma gN:V Ao Ap 8:=Z (F (H (H LN))) gM
lemma gO:V Aq vU 8:=Z (E (H (H LN))) eI
lemma gP:V xV sO 8:=Z (G (F (H LN))) fR
lemma gQ:V Ar sO 6:=Z (H (F (H LN))) dh
lemma gR:V As a3 6:=Z (F (F (H LN))) fT
lemma gS:V yO sO 10:=j8 (c7 cU (E (F (H LN))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (H (H (H LN))) fL) a4) (N (O (F L0)))) (c7 cV (G (E (H LN))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (H (E (H LN))) fM) a4) (N (F L0))) (c7 cZ (F (E (H LN))) (c0 (a9 (H (G (F LD))) (H (E (G LG)))) (I gN a4) (G (E L0))) (c7 a6 (E (E (H LN))) (c0 (a9 (H (G (F LD))) (H (E (E LF)))) (I (b5 (G (G (F LN))) fE) a4) (H (E L0))) (c7 a8 (H (G (F LN))) (c0 (a9 (H (G (F LD))) (F (E (G LG)))) (I gO a4) (F (E L0))) (c7 b8 (F (G (F LN))) (c0 (a9 (H (G (F LD))) (E (E (E LF)))) (I (b5 (E (G (F LN))) fH) a4) (E (E L0))) (c0 (a9 (H (G (F LD))) (E (E (G LG)))) (I gP (I gl (I gQ (I (b7 3583 f2) (I (b7 3583 gR) (I (b7 3583 ga) (I (b7 3583 gb) a4))))))) (O (G L1)))))))))
lemma gT:V AA we 10:=Z (G (H (F LN))) gS
lemma gU:V AB we 9:=Z (H (H (F LN))) ed
lemma gV:V AC AD 8:=Z (F (H (F LN))) ep
lemma gW:V yH yZ 7:=Z (E (H (F LN))) dq
lemma gX:V yI yZ 8:=d7 (a9 (G (G (F LD))) (G (G (H LG)))) (I gW a4) (N (G L1))
lemma gY:V AF we 8:=Z (G (F (F LN))) gX
lemma gZ:V AG AD 7:=Z (H (F (F LN))) gm
lemma hE:V tv Av 7:=d7 (a9 (G (F (G LD))) (F (G (G LG)))) (I (b7 3582 du) a4) (O (O (H L1)))
lemma hH:V AH AD 7:=Z (F (F (F LN))) hE
lemma hI:V zP AD 12:=j8 (c7 cW (E (F (F LN))) (t5 [] (b5 (G (E (F LN))) gv)) (c7 a8 (H (E (F LN))) (c0 (a9 (G (H (F LD))) (H (G (H LG)))) (I (b5 (F (E (F LN))) gD) a4) (N (O (H L1)))) (c7 b8 (E (E (F LN))) (c0 (a9 (G (H (F LD))) (H (G (H LG)))) (I (b5 (G (G (E LN))) gE) a4) (N (H L1))) (c7 cP (H (G (E LN))) (c0 (a9 (G (H (F LD))) (H (G (H LG)))) (I (b5 (F (G (E LN))) gI) a4) (O (F L1))) (c7 cU (E (G (E LN))) (c0 (a9 (G (H (F LD))) (F (G (H LG)))) (I (b5 (G (H (E LN))) gJ) a4) (N (F L1))) (c7 cV (H (H (E LN))) (c0 (a9 (G (H (F LD))) (E (G (H LG)))) (I (b5 (F (H (E LN))) gK) a4) (O (O (E L1)))) (c7 cX (E (H (E LN))) (c0 (a9 (G (H (F LD))) (G (H (H LG)))) (I (b5 (G (F (E LN))) gL) a4) (N (O (E L1)))) (c7 cY (H (F (E LN))) (c0 (a9 (G (H (F LD))) (G (H (H LG)))) (I (b5 (F (F (E LN))) eB) a4) (N (E L1))) (c0 (a9 (G (H (F LD))) (H (H (H LG)))) (I (b5 (E (F (E LN))) gT) (I (b5 (E (F (E LN))) gU) (I gV (I (b5 (E (F (E LN))) fR) (I (b5 (E (F (E LN))) gY) (I (b5 (E (F (E LN))) eR) (I gZ (I hH a4)))))))) (G L2))))))))))
lemma hJ:V wy AW 5:=d7 (a9 (H (F (H LD))) (H (H (F LF)))) a4 (O (H L2))
lemma hQ:V AX AW 5:=Z (G (E (E LN))) hJ
lemma hU:V AY AW 7:=d7 (a9 (H (H (F LD))) (F (H (H LG)))) (I hQ a4) (N (H L2))
lemma hV:V A6 AW 8:=d7 (a9 (F (H (F LD))) (E (H (H LG)))) (I hU a4) (O (F L2))
lemma hW:V Bc AW 8:=Z (H (E (E LN))) hV
lemma hX:V Bd AW 8:=Z (F (E (E LN))) hV
lemma hY:V Be uD 5:=Z (E (E (E LN))) hJ
lemma hZ:V tQ uD 7:=d7 (a9 (G (E (G LD))) (G (F (H LG)))) (I hY a4) (N (F L2))
lemma ia:V Bg AW 7:=Z (G (G (G LO))) hZ
lemma ib:V Bh AW 8:=d7 (a9 (E (H (F LD))) (H (F (H LG)))) (I ia a4) (O (E L2))
lemma ic:V Bj AW 8:=Z (H (G (G LO))) ib
lemma ie:V Bk a3 8:=d7 (a9 (G (F (F LD))) (F (F (H LG)))) (I dz a4) (N (E L2))
lemma ig:V Bm a3 8:=Z (F (G (G LO))) ie
lemma ii:V Bn AW 7:=Z (E (G (G LO))) hZ
lemma ij:V Bo AW 7:=Z (G (H (G LO))) hZ
lemma ik:V Bp AW 7:=Z (H (H (G LO))) hZ
lemma il:V Bq AW 7:=Z (F (H (G LO))) hU
lemma im:V Br AW 11:=d7 (a9 (H (F (F LD))) (E (F (H LG)))) (I hW (I hX (I ic (I (b7 4091 ig) (I ii (I ij (I ik (I il a4)))))))) (G (G L3))
lemma io:V Bw AW 11:=Z (E (H (G LO))) im
lemma ip:V Bx AW 8:=Z (G (F (G LO))) ib
lemma iq:V By AW 7:=Z (H (F (G LO))) hZ
lemma ir:V Bz AW 8:=d7 (a9 (F (F (F LD))) (G (E (H LG)))) (I iq a4) (H (G L3))
lemma it:V BB AW 8:=Z (F (F (G LO))) ir
lemma iu:V BC AW 7:=Z (E (F (G LO))) hZ
lemma iv:V BD AW 8:=d7 (a9 (E (F (F LD))) (H (E (H LG)))) (I iu a4) (F (G L3))
lemma iw:V BF AW 8:=Z (G (E (G LO))) iv
lemma ix:V BG AW 7:=Z (H (E (G LO))) hZ
lemma iy:V BH AW 10:=d7 (a9 (G (E (F LD))) (F (E (H LG)))) (I ib (I ip (I it (I iw (I ix (I iu a4)))))) (E (G L3))
lemma iz:V BL AW 10:=Z (F (E (G LO))) iy
lemma iA:V BM AW 7:=Z (E (E (G LO))) hZ
lemma iB:V BN AW 7:=Z (G (G (H LO))) hU
lemma iC:V BO AW 5:=Z (H (G (H LO))) hJ
lemma iD:V BP AW 5:=Z (F (G (H LO))) hJ
lemma iE:V BQ AW 10:=d7 (a9 (H (E (F LD))) (E (E (H LG)))) (I iq (I iu (I iA (I iB (I iC (I iD a4)))))) (G (H L3))
lemma iH:V BU AW 10:=Z (E (G (H LO))) iE
lemma iI:V BV AW 8:=Z (G (H (H LO))) hV
lemma iJ:V BW AW 8:=Z (H (H (H LO))) hV
lemma iK:V BX AW 8:=Z (F (H (H LO))) ib
lemma iM:V BY AW 7:=Z (E (H (H LO))) hU
lemma iN:V BZ AW 8:=d7 (a9 (F (E (F LD))) (G (G (F LG)))) (I iM a4) (H (H L3))
lemma iO:V B7 AW 8:=Z (G (F (H LO))) iN
lemma iP:V B8 AW 10:=d7 (a9 (E (E (F LD))) (H (G (F LG)))) (I iI (I iJ (I iK (I ic (I iN (I iO a4)))))) (F (H L3))
lemma iQ:V Ca wM 5:=d7 (a9 (G (G (E LD))) (F (G (F LG)))) a4 (E (H L3))
lemma iR:V Cc Cd 8:=d7 (a9 (H (G (E LD))) (E (G (F LG)))) (I (b5 (H (F (H LO))) iQ) a4) (G (F L3))
lemma iS:V Cf Cg 8:=Z (F (F (H LO))) iR
lemma iT:V Cf Ch 8:=Z (E (F (H LO))) iR
lemma iU:V Ci Cd 8:=d7 (a9 (F (G (E LD))) (G (H (F LG)))) (I (b7 4090 du) a4) (H (F L3))
lemma iV:V Ck Cl 8:=Z (G (E (H LO))) iU
lemma iW:V Be sJ 5:=Z (H (E (H LO))) ff
lemma iX:V tQ Cm 8:=d7 (a9 (G (E (G LD))) (H (H (F LG)))) (I (b5 (F (E (H LO))) iW) a4) (F (F L3))
lemma iY:V Cn Co 8:=Z (E (E (H LO))) iX
lemma iZ:V Cp Cq 8:=Z (G (G (F LO))) iX
lemma ja:V Cr AW 8:=Z (H (G (F LO))) hV
lemma jb:V Cs AW 8:=Z (F (G (F LO))) ib
lemma jc:V Ct a3 8:=Z (E (G (F LO))) ie
lemma jd:V Cu AW 8:=Z (G (H (F LO))) ib
lemma je:V Cv AW 5:=Z (H (H (F LO))) hJ
lemma jf:V Cw AW 5:=Z (F (H (F LO))) hJ
lemma jg:V Cx AW 10:=j8 (c7 b8 (E (H (F LO))) (c0 (a9 (E (G (E LD))) (F (H (F LG)))) (I iS a4) (E (F L3))) (c7 b9 (G (F (F LO))) (c0 (a9 (E (G (E LD))) (F (H (F LG)))) (I iT a4) (G (E L3))) (c7 cP (H (F (F LO))) (c0 (a9 (E (G (E LD))) (E (H (F LG)))) (I iV a4) (H (E L3))) (c7 cU (F (F (F LO))) (c0 (a9 (E (G (E LD))) (G (F (F LG)))) (I iY a4) (F (E L3))) (c7 cY (E (F (F LO))) (c0 (a9 (E (G (E LD))) (H (F (F LG)))) (I iZ a4) (E (E L3))) (c7 cV (G (E (F LO))) (c0 (a9 (E (G (E LD))) (F (F (F LG)))) (I (b5 (H (E (F LO))) hX) (I (b5 (H (E (F LO))) ja) (I (b5 (H (E (F LO))) jb) (I (b7 3963 jc) a4)))) (G (G L4))) (c0 (a9 (E (G (E LD))) (E (F (F LG)))) (I jb (I jd (I (b7 4091 jc) (I il (I je (I iD (I jf a4))))))) (H (G L4)))))))))
lemma jh:V CH a3 7:=d7 (a9 (G (H (E LD))) (G (E (F LG)))) (I fX a4) (F (G L4))
lemma ji:V CK a3 6:=Z (F (E (F LO))) fU
lemma jj:V CL a3 9:=d7 (a9 (H (H (E LD))) (H (E (F LG)))) (I fZ (I jh (I ji a4))) (E (G L4))
lemma jk:V CN a3 9:=Z (E (E (F LO))) jj
lemma jl:V CO a3 6:=Z (G (G (E LO))) fU
lemma jm:V Ci a3 6:=d7 (a9 (F (G (E LD))) (F (E (F LG)))) (I du a4) (G (H L4))
lemma jn:V CP a3 6:=Z (H (G (E LO))) jm
lemma jo:V CQ a3 5:=Z (F (G (E LO))) du
lemma jp:V CR a3 8:=d7 (a9 (F (H (E LD))) (E (E (F LG)))) (I fU (I jl (I jn (I dw (I jo (I gx a4)))))) (H (H L4))
lemma jq:V CW a3 7:=d7 (a9 (E (H (E LD))) (G (G (E LG)))) (I ji a4) (F (H L4))
lemma jr:V CZ a3 6:=Z (E (G (E LO))) jm
lemma js:V C0 a3 9:=d7 (a9 (G (F (E LD))) (H (G (E LG)))) (I jp (I jq (I ji (I jr a4)))) (E (H L4))
lemma jt:V C4 a3 9:=Z (G (H (E LO))) js
lemma ju:V C5 sO 8:=d7 (a9 (H (F (E LD))) (F (G (E LG)))) (I gq a4) (G (F L4))
lemma jv:V C8 yZ 8:=Z (H (H (E LO))) ju
lemma jw:V Da AW 8:=Z (F (H (E LO))) ir
lemma jx:V Db AW 8:=Z (E (H (E LO))) ir
lemma jy:V Dc yZ 8:=Z (G (F (E LO))) dF
lemma jz:V sP Ax 8:=d7 (a9 (F (G (G LD))) (H (E (H LF)))) (I (b5 (E (G (F LN))) dX) (I (b5 (E (G (F LN))) eE) a4)) (H (F L4))
lemma jA:V vR Dd 8:=Z (H (F (E LO))) jz
lemma jB:V De Dd 8:=Z (F (F (E LO))) fd
lemma jC:V sP ww 8:=d7 (a9 (F (G (G LD))) (E (G (E LG)))) (I (b5 (F (E (E LL))) eD) a4) (F (F L4))
lemma jD:V Df Dd 8:=Z (E (F (E LO))) jC
lemma jE:V Dh Dd 8:=Z (G (E (E LO))) fh
lemma jF:V vX Dd 11:=d7 (a9 (F (H (H LD))) (G (H (E LG)))) (I jA (I jB (I jD (I jE a4)))) (E (F L4))
lemma jG:V vX Dj 11:=Z (H (E (E LO))) jF
lemma jH:V AA yZ 10:=Z (F (E (E LO))) gg
lemma jI:V CR uD 9:=d7 (a9 (F (H (E LD))) (H (H (E LG)))) (I gz a4) (G (E L4))
lemma jJ:V Dl wM 9:=Z (E (E (E LO))) jI
lemma jK:V Dm wM 10:=d7 (a9 (F (F (E LD))) (F (H (E LG)))) (I jJ a4) (H (E L4))
lemma jL:V Dm uD 10:=Z (G (G (G LP))) jK
lemma jM:V Be ts 5:=Z (H (G (G LP))) ff
lemma jN:V tQ Dq 8:=d7 (a9 (G (E (G LD))) (H (H (F LG)))) (I (b5 (F (G (G LP))) jM) a4) (F (E L4))
lemma jO:V CO wG 8:=Z (E (G (G LP))) jN
lemma jP:V tQ wI 8:=d7 (a9 (G (E (G LD))) (F (G (F LF)))) (I (b5 (E (H (G LM))) di) a4) (E (E L4))
lemma jQ:V CO yT 8:=Z (G (H (G LP))) jP
lemma jR:V Dr xR 8:=Z (H (H (G LP))) gM
lemma jS:V ti ww 8:=Z (F (H (G LP))) fa
lemma jT:V tz we 7:=Z (E (H (G LP))) gq
lemma jU:V Ds we 6:=Z (G (F (G LP))) dn
lemma jV:V Dt we 6:=Z (H (F (G LP))) dh
lemma jW:V wq a3 6:=Z (F (F (G LP))) fU
lemma jX:V tH we 9:=j8 (c7 a6 (F (H (F LM))) (c0 (a9 (F (F (G LD))) (E (H (E LG)))) (I jO a4) (G (G L5))) (c7 b8 (H (F (F LM))) (c0 (a9 (F (F (G LD))) (E (H (E LG)))) (I jQ a4) (H (G L5))) (c7 cP (E (F (F LM))) (c0 (a9 (F (F (G LD))) (G (F (E LG)))) (I jR a4) (F (G L5))) (c7 cU (G (E (F LM))) (c0 (a9 (F (F (G LD))) (H (F (E LG)))) (I jS a4) (E (G L5))) (c0 (a9 (F (F (G LD))) (F (F (E LG)))) (I jT (I jU (I jV (I (b7 4079 jl) (I (b7 4079 jW) a4))))) (G (H L5)))))))
lemma jY:V tH ts 9:=Z (E (F (G LP))) jX
lemma jZ:V tQ sJ 7:=d7 (a9 (G (E (G LD))) (F (E (G LF)))) (I di a4) (H (H L5))
lemma j3:V CO sF 7:=Z (G (E (G LP))) jZ
lemma j4:V DD a3 5:=Z (H (E (G LP))) du
lemma j5:V DE a3 5:=Z (F (E (G LP))) gx
lemma j7:V tH sF 9:=d7 (a9 (F (F (G LD))) (E (F (E LG)))) (I j3 (I (b7 4087 dN) (I dh (I (b7 4087 jW) (I (b7 4087 j4) (I (b7 4087 j5) a4)))))) (F (H L5))
lemma kc:V DG ts 9:=Z (E (E (G LP))) j7
lemma kd:V Dm ts 10:=d7 (a9 (F (F (E LD))) (G (E (E LG)))) (I jY (I kc a4)) (E (H L5))
lemma ke:V Dm sF 10:=d7 (a9 (F (F (E LD))) (H (E (E LG)))) (I j7 a4) (G (F L5))
lemma kf:V Dl sJ 9:=Z (G (G (H LP))) jI
lemma kg:V uK wM 8:=Z (H (G (H LP))) gy
lemma kh:V tH wM 9:=d7 (a9 (F (F (G LD))) (F (E (E LG)))) (I kg a4) (H (F L5))
lemma kk:V DG sJ 9:=Z (F (G (H LP))) kh
lemma kl:V Dm sJ 10:=d7 (a9 (F (F (E LD))) (E (E (E LG)))) (I kf (I kk a4)) (F (F L5))
lemma km:V DG we 9:=Z (E (G (H LP))) dP
lemma kn:V Dm we 10:=d7 (a9 (F (F (E LD))) (G (G (G LH)))) (I km a4) (E (F L5))
lemma ko:V DM a3 6:=Z (G (H (H LP))) fV
lemma kp:V tF a3 6:=Z (H (H (H LP))) fV
lemma kq:V DN a3 6:=Z (F (H (H LP))) jm
lemma kr:V DO a3 6:=Z (E (H (H LP))) jm
lemma ks:V DP a3 8:=d7 (a9 (E (F (E LD))) (H (G (G LH)))) (I ko (I kp (I jn (I kq (I kr a4))))) (G (E L5))
lemma kt:V Dl a3 8:=Z (G (F (H LP))) jp
lemma ku:V vp a3 7:=Z (H (F (H LP))) dz
lemma kv:V tv a3 6:=d7 (a9 (G (F (G LD))) (F (G (G LH)))) (I du a4) (H (E L5))
lemma kx:V uC a3 6:=Z (F (F (H LP))) kv
lemma ky:V Dm a3 10:=j8 (c7 a6 (E (F (H LP))) (t5 [] jK) (c7 a8 (G (E (H LP))) (t5 [a6] jL) (c7 cU (H (E (H LP))) (t5 [a8,a6] kd) (c7 b8 (F (E (H LP))) (t5 [cU,a8,a6] ke) (c7 cV (E (E (H LP))) (t5 [b8,cU,a8,a6] kl) (c7 b9 (G (G (F LP))) (t5 [cV,b8,cU,a8,a6] kn) (c0 (a9 (F (F (E LD))) (E (G (G LH)))) (I ks (I jp (I kt (I dB (I ku (I dN (I kx (I fU a4)))))))) (F (E L5)))))))))
lemma kz:V sU a3 6:=Z (H (G (F LP))) fT
lemma kA:V s7 a3 6:=Z (F (G (F LP))) fX
lemma kB:V tj a3 8:=d7 (a9 (E (H (G LD))) (G (H (G LH)))) (I dB (I kz (I kA a4))) (E (E L5))
lemma kC:V DV a3 6:=Z (E (G (F LP))) fU
lemma kD:V DW a3 6:=Z (G (H (F LP))) jm
lemma kE:V DX a3 8:=d7 (a9 (G (E (E LD))) (H (H (G LH)))) (I dB (I fU (I kC (I kD a4)))) (G (G L6))
lemma kF:V DZ a3 9:=d7 (a9 (H (E (E LD))) (F (H (G LH)))) (I kB (I kE a4)) (H (G L6))
lemma kG:V EB a3 8:=Z (H (H (F LP))) jp
lemma kH:V EC a3 8:=Z (F (H (F LP))) jp
lemma kI:V ED a3 6:=Z (E (H (F LP))) fT
lemma kJ:V EE a3 6:=Z (G (F (F LP))) fU
lemma kK:V EF a3 6:=Z (H (F (F LP))) fV
lemma kL:V EG a3 8:=d7 (a9 (F (E (E LD))) (E (H (G LH)))) (I dz (I kI (I kJ (I kK a4)))) (F (G L6))
lemma kM:V EK a3 8:=Z (F (F (F LP))) kL
lemma kN:V EL a3 8:=Z (E (F (F LP))) kL
lemma kO:V EM a3 8:=Z (G (E (F LP))) kB
lemma kP:V uB a3 8:=Z (H (E (F LP))) fZ
lemma kQ:V EN a3 11:=d7 (a9 (E (E (E LD))) (G (F (G LH)))) (I ky (I kF (I kG (I kH (I kM (I kN (I kO (I kP a4)))))))) (E (G L6))
lemma kR:V EP yZ 7:=Z (F (E (F LP))) jZ
lemma kS:V EQ a3 6:=Z (E (E (F LP))) fX
lemma kT:V A6 a3 7:=d7 (a9 (F (H (F LD))) (H (F (G LH)))) (I kS a4) (G (H L6))
lemma kU:V Bd a3 7:=Z (G (G (E LP))) kT
lemma kV:V ES a3 7:=Z (H (G (E LP))) jq
lemma kW:V ET a3 7:=Z (F (G (E LP))) jq
lemma kX:V EU yZ 11:=d7 (a9 (O (G (G LE))) (F (F (G LH)))) (I gh (I kR (I (b7 2047 kU) (I (b7 2047 kV) (I (b7 2047 kW) a4))))) (H (H L6))
lemma kY:V EZ a3 7:=Z (E (G (E LP))) dz
lemma kZ:V wg sF 9:=d7 (a9 (E (H (H LD))) (E (F (G LH)))) (I ex (I ds (I (b7 4087 dB) (I (b7 4087 kY) a4)))) (F (H L6))
lemma la:V wg ts 9:=Z (G (H (E LP))) kZ
lemma lc:V vM ts 10:=d7 (a9 (G (F (H LD))) (G (E (G LH)))) (I la a4) (E (H L6))
lemma ld:V vz sF 8:=Z (H (H (E LP))) ex
lemma lf:V E9 sF 9:=d7 (a9 (N (G (G LE))) (H (E (G LH)))) (I ld (I dY a4)) (G (F L6))
lemma lg:V E9 ts 9:=Z (F (H (E LP))) lf
lemma lh:V Fz ts 10:=d7 (a9 (O (O (H (G LE)))) (F (E (G LH)))) (I lg a4) (H (F L6))
lemma li:V FD ts 11:=d7 (a9 (N (O (H (G LE)))) (E (E (G LH)))) (I lc (I lh a4)) (F (F L6))
lemma lj:V tB FJ 8:=d7 (a9 (H (F (G LD))) (G (E (G LG)))) (I (b5 (E (H (E LP))) dD) a4) (E (F L6))
lemma lk:V EF FK 8:=Z (G (F (E LP))) lj
lemma ll:V tB At 8:=d7 (a9 (H (F (G LD))) (G (G (H LH)))) (I (b7 3455 du) a4) (G (E L6))
lemma lm:V EF FL 8:=Z (H (F (E LP))) ll
lemma ln:V EF FM 8:=Z (F (F (E LP))) lj
lemma lp:V Ci ts 7:=d7 (a9 (F (G (E LD))) (H (G (H LH)))) (I dD a4) (H (E L6))
lemma lq:V FN vm 7:=Z (E (F (E LP))) lp
lemma lr:V EE vm 7:=Z (G (E (E LP))) hZ
lemma lu:V xK uD 5:=d7 (a9 (G (E (H LD))) (F (G (H LH)))) a4 (F (E L6))
lemma lv:V FO vm 5:=Z (H (E (E LP))) lu
lemma lw:V tu a3 5:=Z (F (E (E LP))) du
lemma lx:V EG vm 9:=j8 (c7 cU (E (E (E LP))) (c0 (a9 (F (E (E LD))) (E (G (H LH)))) (I lk a4) (E (E L6))) (c7 cX (G (G (G LQ))) (c0 (a9 (F (E (E LD))) (E (G (H LH)))) (I lm a4) (G (G L9))) (c7 cY (H (G (G LQ))) (c0 (a9 (F (E (E LD))) (E (G (H LH)))) (I ln a4) (H (G L9))) (c7 a8 (F (G (G LQ))) (c0 (a9 (F (E (E LD))) (G (H (H LH)))) (I en a4) (F (G L9))) (c0 (a9 (F (E (E LD))) (H (H (H LH)))) (I lq (I lr (I em (I lv (I (b7 3839 lw) a4))))) (E (G L9)))))))
lemma ly:V FT vm 10:=d7 (a9 (N (H (G LE))) (F (H (H LH)))) (I lx a4) (G (H L9))
lemma lz:V FV sJ 10:=Z (E (G (G LQ))) ly
lemma lA:V vM sJ 10:=d7 (a9 (G (F (H LD))) (E (H (H LH)))) (I dC a4) (H (H L9))
lemma lB:V FD sJ 11:=d7 (a9 (N (O (H (G LE)))) (G (F (H LH)))) (I lz (I lA a4)) (F (H L9))
lemma lC:V wg we 9:=d7 (a9 (E (H (H LD))) (H (F (H LH)))) (I eR a4) (E (H L9))
lemma lD:V wg sO 9:=Z (G (H (G LQ))) lC
lemma lE:V vM sO 10:=d7 (a9 (G (F (H LD))) (G (E (G LH)))) (I lD a4) (G (F L9))
lemma lF:V E9 we 9:=d7 (a9 (N (G (G LE))) (F (F (H LH)))) (I eR a4) (H (F L9))
lemma lG:V E9 sO 9:=Z (H (H (G LQ))) lF
lemma lH:V Fz sO 10:=d7 (a9 (O (O (H (G LE)))) (F (E (G LH)))) (I lG a4) (F (F L9))
lemma lI:V FD sO 11:=d7 (a9 (N (O (H (G LE)))) (E (E (G LH)))) (I lE (I lH a4)) (E (F L9))
lemma lJ:V EZ FZ 8:=Z (F (H (G LQ))) fa
lemma lK:V vv wM 7:=d7 (a9 (E (G (H LD))) (E (F (H LH)))) (I (b7 4094 fY) a4) (G (E L9))
lemma lL:V F1 a3 6:=Z (E (H (G LQ))) fX
lemma lM:V wg wM 9:=j8 (c7 b8 (H (G (H LM))) (c0 (a9 (E (H (H LD))) (G (E (H LH)))) (I fm a4) (H (E L9))) (c7 b9 (F (G (H LM))) (c0 (a9 (E (H (H LD))) (G (E (H LH)))) (I fp a4) (F (E L9))) (c7 cP (E (G (H LM))) (c0 (a9 (E (H (H LD))) (H (E (H LH)))) (I fs a4) (E (E L9))) (c7 cU (G (F (G LQ))) (c0 (a9 (E (H (H LD))) (F (E (H LH)))) (I lJ a4) (G (G Ma))) (c0 (a9 (E (H (H LD))) (E (E (H LH)))) (I lK (I (b7 4094 dB) (I (b7 4094 kY) (I fy (I (b7 4094 fz) (I (b7 4094 lL) a4)))))) (H (G Ma)))))))
lemma lN:V F5 wM 10:=d7 (a9 (O (O (F (G LE)))) (G (G (F LH)))) (I lM a4) (F (G Ma))
lemma lO:V tB xG 8:=d7 (a9 (H (F (G LD))) (G (G (H LH)))) (I (b7 4092 du) a4) (E (G Ma))
lemma lP:V EF xG 8:=Z (H (F (G LQ))) lO
lemma lQ:V tB wE 8:=d7 (a9 (H (F (G LD))) (G (E (G LG)))) (I (b5 (G (H (G LM))) dn) a4) (G (H Ma))
lemma lR:V EF Ga 8:=Z (F (F (G LQ))) lQ
lemma lS:V Gb xG 8:=d7 (a9 (N (O (F (G LE)))) (H (G (F LH)))) (I (b7 4092 lw) a4) (H (H Ma))
lemma lT:V Gb xI 8:=Z (E (F (G LQ))) lS
lemma lU:V Gd a3 5:=Z (G (E (G LQ))) du
lemma lV:V EG uD 9:=j8 (c7 a6 (H (E (G LQ))) (c0 (a9 (F (E (E LD))) (E (G (H LH)))) (I lP a4) (F (H Ma))) (c7 b8 (F (E (G LQ))) (c0 (a9 (F (E (E LD))) (E (G (H LH)))) (I lR a4) (E (H Ma))) (c7 b9 (E (E (G LQ))) (c0 (a9 (F (E (E LD))) (F (G (F LH)))) (I lT a4) (G (F Ma))) (c7 cW (G (G (H LQ))) (c0 (a9 (F (E (E LD))) (G (H (H LH)))) (I en a4) (H (F Ma))) (c0 (a9 (F (E (E LD))) (E (G (F LH)))) (I eY (I eZ (I (b7 4093 kK) (I (b7 4093 lw) (I (b7 4093 lU) (I (b7 4093 dv) (I (b7 4093 dy) a4))))))) (F (F Ma)))))))
lemma lW:V Gh wM 9:=Z (H (G (H LQ))) lV
lemma lX:V sP ts 7:=d7 (a9 (F (G (G LD))) (G (G (H LF)))) (I eD a4) (E (F Ma))
lemma lY:V ED sF 7:=Z (F (G (H LQ))) lX
lemma lZ:V EE sF 7:=Z (E (G (H LQ))) jZ
lemma ma:V EF sF 7:=Z (G (H (H LQ))) dL
lemma mb:V EG sF 9:=d7 (a9 (F (E (E LD))) (G (H (F LH)))) (I dU (I lY (I lZ (I ma (I (b7 4087 dz) a4))))) (G (E Ma))
lemma md:V Gh sF 9:=Z (H (H (H LQ))) mb
lemma me:V sP wI 8:=d7 (a9 (F (G (G LD))) (H (H (F LH)))) (I (b5 (E (H (G LM))) iW) a4) (H (E Ma))
lemma mf:V As Gj 8:=Z (F (H (H LQ))) me
lemma mg:V Gh sJ 9:=Z (E (H (H LQ))) lx
lemma mh:V Gh a3 8:=Z (G (F (H LQ))) kL
lemma mi:V vz uD 7:=Z (H (F (H LQ))) lK
lemma mj:V Gk a3 7:=d7 (a9 (N (F (G LE))) (F (H (F LH)))) (I kq (I lL a4)) (F (E Ma))
lemma mk:V F5 uD 10:=j8 (c7 a6 (H (E (G LQ))) (c0 (a9 (O (O (F (G LE)))) (E (H (F LH)))) (I (b5 (F (F (H LQ))) lW) a4) (E (E Ma))) (c7 b8 (F (E (G LQ))) (c0 (a9 (O (O (F (G LE)))) (E (H (F LH)))) (I (b5 (E (F (H LQ))) md) a4) (G (G Mb))) (c7 b9 (E (E (G LQ))) (c0 (a9 (O (O (F (G LE)))) (G (F (F LH)))) (I (b5 (G (E (H LQ))) lF) a4) (H (G Mb))) (c7 cP (H (E (H LQ))) (c0 (a9 (O (O (F (G LE)))) (H (F (F LH)))) (I mf a4) (F (G Mb))) (c7 cU (F (E (H LQ))) (c0 (a9 (O (O (F (G LE)))) (G (F (F LH)))) (I (b5 (E (E (H LQ))) lg) a4) (E (G Mb))) (c7 cV (G (G (F LQ))) (c0 (a9 (O (O (F (G LE)))) (E (H (F LH)))) (I (b5 (F (E (H LO))) mg) a4) (G (H Mb))) (c0 (a9 (O (O (F (G LE)))) (F (F (F LH)))) (I (b7 4093 mh) (I (b7 4093 fZ) (I mi (I hZ (I (b7 4093 mj) (I (b7 4093 kD) (I (b7 4093 kq) (I lu a4)))))))) (H (H Mb)))))))))
lemma ml:V F5 ts 10:=d7 (a9 (O (O (F (G LE)))) (E (F (F LH)))) (I la (I lg a4)) (F (H Mb))
lemma mm:V As sF 7:=Z (H (G (F LQ))) lX
lemma mo:V F5 sF 11:=d7 (a9 (O (O (F (G LE)))) (G (E (F LH)))) (I md (I kZ (I d0 (I lf (I ex (I dS (I dU (I dW (I mm a4))))))))) (E (H Mb))
lemma mq:V wg sJ 9:=Z (F (G (F LQ))) lM
lemma mr:V F5 sJ 10:=d7 (a9 (O (O (F (G LE)))) (H (E (F LH)))) (I mg (I mq a4)) (G (F Mb))
lemma ms:V F5 we 10:=d7 (a9 (O (O (F (G LE)))) (G (G (F LH)))) (I lC a4) (H (F Mb))
lemma mt:V F5 sO 10:=d7 (a9 (O (O (F (G LE)))) (E (F (F LH)))) (I lD (I lG a4)) (F (F Mb))
lemma mu:V Gu tA 6:=Z (E (G (F LQ))) dn
lemma mv:V vs tA 5:=Z (G (H (F LQ))) es
lemma mw:V Gv tA 5:=Z (H (H (F LQ))) lu
lemma mx:V wg tA 9:=d7 (a9 (E (H (H LD))) (F (E (F LH)))) (I (b7 4063 kY) (I mu (I mv (I mw (I (b7 4063 j4) a4))))) (E (F Mb))
lemma my:V F5 tA 10:=d7 (a9 (O (O (F (G LE)))) (G (G (F LH)))) (I mx a4) (G (E Mb))
lemma mz:V wg sZ 9:=Z (F (H (F LQ))) mx
lemma mA:V Gx a3 6:=Z (E (H (F LQ))) fU
lemma mB:V Gy sZ 5:=Z (G (F (F LQ))) lu
lemma mC:V F5 sZ 10:=d7 (a9 (O (O (F (G LE)))) (E (E (F LH)))) (I mz (I (b7 3071 kE) (I dp (I (b7 3071 fT) (I (b7 3071 kC) (I (b7 3071 mA) (I (b7 3071 kD) (I mB a4)))))))) (H (E Mb))
lemma mD:V xU a3 6:=Z (H (F (F LQ))) fT
lemma mE:V vv a3 6:=d7 (a9 (E (G (H LD))) (G (G (E LH)))) (I fY a4) (F (E Mb))
lemma mF:V vz a3 6:=Z (F (F (F LQ))) mE
lemma mG:V F5 a3 10:=j8 (c7 a6 (E (F (H LP))) (t5 [] lN) (c7 a8 (G (E (H LP))) (t5 [a6] mk) (c7 cU (H (E (H LP))) (t5 [a8,a6] ml) (c7 b8 (F (E (H LP))) (t5w [cU,a8,a6] (by decide) mo) (c7 cV (E (E (H LP))) (t5 [b8,cU,a8,a6] mr) (c7 b9 (G (G (F LP))) (t5 [cV,b8,cU,a8,a6] ms) (c7 cX (E (F (F LQ))) (t5 [b9,cV,b8,cU,a8,a6] mt) (c7 cP (G (E (F LQ))) (t5 [cX,b9,cV,b8,cU,a8,a6] my) (c7 cY (H (E (F LQ))) (t5 [cP,cX,b9,cV,b8,cU,a8,a6] mC) (c0 (a9 (O (O (F (G LE)))) (H (G (E LH)))) (I fZ (I dB (I kY (I gR (I mD (I mF (I fU (I kC (I mA (I kD (I kq (I fX a4)))))))))))) (E (E Mb))))))))))))
lemma mH:V FD sZ 11:=d7 (a9 (N (O (H (G LE)))) (F (G (E LH)))) (I (b7 3071 mG) a4) (G (G Mc))
lemma mI:V yO wM 10:=d7 (a9 (H (G (F LD))) (H (E (E LF)))) (I fE a4) (H (G Mc))
lemma mJ:V GF uD 9:=Z (F (E (F LQ))) lV
lemma mK:V GG uD 10:=d7 (a9 (O (O (E (G LE)))) (E (G (E LH)))) (I mJ a4) (F (G Mc))
lemma mL:V GK wM 10:=Z (E (E (F LQ))) mK
lemma mM:V FD wM 11:=d7 (a9 (N (O (H (G LE)))) (G (H (E LH)))) (I mI (I mL a4)) (E (G Mc))
lemma mN:V Ao xG 8:=Z (G (G (E LQ))) lO
lemma mO:V sP wp 8:=d7 (a9 (F (G (G LD))) (H (H (E LH)))) (I (b5 (H (G (E LQ))) dX) (I (b5 (E (H (E LL))) iW) a4)) (G (H Mc))
lemma mP:V As Go 8:=Z (F (G (E LQ))) mO
lemma mQ:V yN Cm 8:=Z (E (G (E LQ))) iX
lemma mR:V yC uD 7:=Z (G (H (E LQ))) hZ
lemma mS:V yD uD 8:=d7 (a9 (E (E (H LD))) (F (H (E LH)))) (I mR a4) (H (H Mc))
lemma mT:V Aq a3 6:=Z (H (H (E LQ))) fT
lemma mU:V xV uD 8:=d7 (a9 (F (E (H LD))) (E (H (E LH)))) (I (b7 4093 mT) a4) (F (H Mc))
lemma mV:V yN uD 7:=Z (F (H (E LQ))) hZ
lemma mW:V vR a3 6:=Z (E (H (E LQ))) fT
lemma mX:V GQ a3 7:=d7 (a9 (N (O (E (G LE)))) (G (F (E LH)))) (I kI (I mW a4)) (E (H Mc))
lemma mY:V GS a3 7:=Z (G (F (E LQ))) mX
lemma mZ:V yO uD 10:=j8 (c7 a6 (H (E (G LQ))) (c0 (a9 (H (G (F LD))) (H (E (G LG)))) (I mN a4) (G (F Mc))) (c7 b8 (F (E (G LQ))) (c0 (a9 (H (G (F LD))) (E (E (E LF)))) (I (b5 (E (F (H LQ))) fH) a4) (H (F Mc))) (c7 b9 (E (E (G LQ))) (c0 (a9 (H (G (F LD))) (F (E (E LF)))) (I fG a4) (F (F Mc))) (c7 cP (H (E (H LQ))) (c0 (a9 (H (G (F LD))) (H (F (E LH)))) (I mf a4) (E (F Mc))) (c7 cU (F (E (H LQ))) (c0 (a9 (H (G (F LD))) (H (F (E LH)))) (I mP a4) (G (E Mc))) (c7 cV (G (G (F LQ))) (c0 (a9 (H (G (F LD))) (F (F (E LH)))) (I mQ a4) (H (E Mc))) (c0 (a9 (H (G (F LD))) (E (F (E LH)))) (I mS (I mU (I (b7 4093 f0) (I mV (I (b7 4093 mY) (I (b7 4093 gR) (I (b7 4093 mD) (I (b7 4093 ga) a4)))))))) (F (E Mc)))))))))
lemma nd:V FD uD 11:=d7 (a9 (N (O (H (G LE)))) (G (E (E LH)))) (I mZ (I (b7 4093 mG) a4)) (E (E Mc))
lemma nf:V GW sF 9:=Z (H (F (E LQ))) mb
lemma ng:V GX sF 7:=Z (F (F (E LQ))) fw
lemma nh:V GY sF 9:=d7 (a9 (N (E (G LE))) (H (E (E LH)))) (I ex (I ng (I fv a4))) (G (G Md))
lemma ni:V G0 sF 9:=Z (E (F (E LQ))) nh
lemma nj:V FD sF 12:=d7 (a9 (N (O (H (G LE)))) (F (E (E LH)))) (I mo (I nf (I fH (I nh (I ni (I (b7 4087 kB) a4)))))) (H (G Md))
lemma nl:V vM we 10:=d7 (a9 (G (F (H LD))) (E (E (E LH)))) (I eR (I fP (I (b7 4079 kB) (I (b7 4079 kz) (I (b7 4079 kA) (I (b7 4079 fC) (I (b7 4079 fD) a4))))))) (F (G Md))
lemma nm:V FD we 11:=d7 (a9 (N (O (H (G LE)))) (G (G (G LI)))) (I nl a4) (E (G Md))
lemma nn:V AC a3 7:=Z (G (E (E LQ))) dz
lemma no:V Hb we 8:=d7 (a9 (O (O (G (H LE)))) (H (G (G LI)))) (I (b7 4079 nn) a4) (G (H Md))
lemma np:V Hf tA 8:=Z (H (E (E LQ))) no
lemma nq:V wW tA 8:=Z (F (E (E LQ))) fP
lemma nr:V Hg tA 8:=Z (E (E (E LQ))) gX
lemma nt:V vM tA 10:=d7 (a9 (G (F (H LD))) (F (G (G LI)))) (I mx (I np (I nq (I (b7 4063 kB) (I nr a4))))) (H (H Md))
lemma nv:V FD tA 11:=d7 (a9 (N (O (H (G LE)))) (G (G (G LI)))) (I nt a4) (F (H Md))
lemma nx:V wW a3 7:=d7 (a9 (E (F (H LD))) (E (G (G LI)))) (I fB a4) (E (H Md))
lemma ny:V yO a3 9:=d7 (a9 (H (G (F LD))) (G (H (G LI)))) (I f0 (I mY (I nx (I f2 a4)))) (G (F Md))
lemma nz:V GF a3 8:=Z (G (G (G LR))) kL
lemma nA:V Hk a3 7:=Z (H (G (G LR))) f2
lemma nB:V Hl a3 7:=Z (F (G (G LR))) jh
lemma nC:V Hm a3 7:=Z (E (G (G LR))) gc
lemma nD:V Hn a3 6:=Z (G (H (G LR))) fX
lemma nE:V GG a3 9:=d7 (a9 (O (O (E (G LE)))) (H (H (G LI)))) (I nz (I nn (I nA (I nB (I nC (I nD a4)))))) (H (F Md))
lemma nF:V GK a3 9:=Z (H (H (G LR))) nE
lemma nG:V y3 a3 7:=Z (F (H (G LR))) dz
lemma nH:V FD a3 11:=j8 (c7 cU (H (E (H LP))) (t5 [] li) (c7 cV (E (E (H LP))) (t5 [cU] lB) (c7 cX (E (F (F LQ))) (t5 [cV,cU] lI) (c7 cY (H (E (F LQ))) (t5 [cX,cV,cU] mH) (c7 a6 (E (F (H LP))) (t5 [cY,cX,cV,cU] mM) (c7 a8 (G (E (H LP))) (t5 [a6,cY,cX,cV,cU] nd) (c7 b8 (F (E (H LP))) (t5w [a8,a6,cY,cX,cV,cU] (by decide) nj) (c7 b9 (G (G (F LP))) (t5 [b8,a8,a6,cY,cX,cV,cU] nm) (c7 cP (G (E (F LQ))) (t5 [b9,b8,a8,a6,cY,cX,cV,cU] nv) (c0 (a9 (N (O (H (G LE)))) (F (H (G LI)))) (I mG (I ny (I nF (I kB (I f0 (I nG a4)))))) (F (F Md))))))))))))
lemma nI:V Hq a3 11:=Z (E (H (G LR))) nH
lemma nJ:V uC we 7:=Z (G (F (G LR))) gq
lemma nK:V uF we 8:=d7 (a9 (E (E (G LD))) (E (H (G LI)))) (I nJ a4) (E (F Md))
lemma nL:V AB yZ 8:=Z (H (F (G LR))) nK
lemma nM:V Hs yZ 8:=Z (F (F (G LR))) no
lemma nN:V Ht sF 11:=Z (E (F (G LR))) mo
lemma nO:V Hu sF 12:=d7 (a9 (N (O (G (H LE)))) (G (F (G LI)))) (I mo (I nN a4)) (G (E Md))
lemma nP:V Hy ts 5:=Z (G (E (G LR))) ff
lemma nQ:V Hz Co 8:=d7 (a9 (N (G (H LE))) (H (F (G LI)))) (I (b5 (H (E (G LR))) nP) a4) (H (E Md))
lemma nR:V Hz Cq 8:=Z (F (E (G LR))) nQ
lemma nS:V HB Cq 8:=Z (E (E (G LR))) iX
lemma nT:V HC Cq 10:=d7 (a9 (O (O (H (H LE)))) (F (F (G LI)))) (I nR (I iZ (I nS a4))) (F (E Md))
lemma nU:V HE Cq 11:=d7 (a9 (N (O (H (H LE)))) (E (F (G LI)))) (I nT a4) (E (E Md))
lemma nV:V Ht a3 10:=Z (G (G (H LR))) mG
lemma nW:V HG ts 9:=Z (H (G (H LR))) ed
lemma nX:V Ci FJ 8:=d7 (a9 (F (G (E LD))) (G (E (G LI)))) (I (b5 (E (H (E LP))) dD) a4) (G (G Me))
lemma nY:V CP xG 8:=Z (F (G (H LR))) nX
lemma nZ:V HH sO 5:=Z (E (G (H LR))) iQ
lemma n5:V Ci At 8:=d7 (a9 (F (G (E LD))) (H (E (G LI)))) (I (b5 (G (H (H LR))) nZ) a4) (H (G Me))
lemma oa:V CP wG 8:=Z (H (H (H LR))) n5
lemma ob:V DM wK 8:=Z (F (H (H LR))) gM
lemma oc:V HJ ts 5:=d7 (a9 (N (H (H LE))) (F (E (G LI)))) a4 (F (G Me))
lemma od:V Ci vO 8:=d7 (a9 (F (G (E LD))) (E (E (G LI)))) (I (b5 (G (F (F LL))) dD) (I (b5 (G (F (F LL))) oc) a4)) (E (G Me))
lemma oe:V HL xC 8:=Z (E (H (H LR))) od
lemma og:V HM wM 6:=Z (G (F (H LR))) dn
lemma oh:V Gu a3 5:=Z (H (F (H LR))) du
lemma oi:V DP wM 9:=j8 (c7 a8 (F (F (H LR))) (c0 (a9 (E (F (E LD))) (G (G (H LI)))) (I nY a4) (G (H Me))) (c7 b9 (F (G (H LM))) (c0 (a9 (E (F (E LD))) (G (G (H LI)))) (I oa a4) (H (H Me))) (c7 cP (E (G (H LM))) (c0 (a9 (E (F (E LD))) (H (G (H LI)))) (I ob a4) (F (H Me))) (c7 cV (G (H (H LM))) (c0 (a9 (E (F (E LD))) (F (G (H LI)))) (I oe a4) (E (H Me))) (c0 (a9 (E (F (E LD))) (E (G (H LI)))) (I og (I (b7 4094 kp) (I (b7 4094 jn) (I (b7 4094 kr) (I (b7 4094 jo) (I (b7 4094 oh) a4)))))) (G (F Me)))))))
lemma oj:V DP ts 9:=Z (E (F (H LR))) oi
lemma ol:V HR ts 8:=Z (G (E (H LR))) dF
lemma on:V wd ts 8:=Z (H (E (H LR))) ex
lemma oo:V Hu ts 12:=d7 (a9 (N (O (G (H LE)))) (G (H (H LI)))) (I (b7 4031 nV) (I nW (I jY (I oj (I dF (I ol (I on (I (b7 4031 jp) a4)))))))) (H (F Me))
lemma oq:V Hu sZ 12:=Z (F (E (H LR))) oo
lemma os:V ti HT 8:=Z (E (E (H LR))) fd
lemma ot:V tz HT 8:=Z (G (G (F LR))) fh
lemma ou:V wq HT 8:=Z (H (G (F LR))) iX
lemma ov:V tH HT 10:=d7 (a9 (F (F (G LD))) (H (H (H LI)))) (I os (I ot (I ou (I (b5 (F (G (F LR))) kg) a4)))) (F (F Me))
lemma ow:V HV HT 11:=d7 (a9 (O (O (F (H LE)))) (F (H (H LI)))) (I ov a4) (E (F Me))
lemma ox:V F5 wl 11:=d7 (a9 (O (O (F (G LE)))) (E (H (H LI)))) (I eU a4) (G (E Me))
lemma oy:V HV wl 11:=d7 (a9 (O (O (F (H LE)))) (G (F (H LI)))) (I eU a4) (H (E Me))
lemma oz:V HY vr 11:=Z (E (G (F LR))) oy
lemma oA:V Hz HZ 8:=Z (G (H (F LR))) nQ
lemma oB:V BC HZ 8:=Z (H (H (F LR))) iX
lemma oC:V BM HZ 8:=Z (F (H (F LR))) iX
lemma oD:V BQ HZ 11:=d7 (a9 (H (E (F LD))) (H (F (H LI)))) (I oA (I oB (I oC a4))) (F (E Me))
lemma oE:V vz sO 8:=Z (E (H (F LR))) eQ
lemma oF:V Ib sO 6:=Z (G (F (F LR))) dh
lemma oG:V G0 vU 10:=d7 (a9 (N (O (F (H LE)))) (F (F (H LI)))) (I (b5 (G (E (F LL))) oE) (I (b5 (G (E (F LL))) dk) (I (b5 (G (E (F LL))) gQ) (I (b5 (G (E (F LL))) oF) a4)))) (E (E Me))
lemma oH:V BU vU 11:=d7 (a9 (N (F (H LE))) (E (F (H LI)))) (I oG a4) (G (G Mf))
lemma oI:V Fz vU 11:=d7 (a9 (O (O (H (G LE)))) (G (E (H LI)))) (I oG a4) (H (G Mf))
lemma oJ:V If Av 11:=Z (H (F (F LR))) oI
lemma oK:V Ig sF 9:=d7 (a9 (O (O (E (H LE)))) (H (E (H LI)))) (I gy a4) (F (G Mf))
lemma oL:V Ii sF 8:=Z (F (F (F LR))) gy
lemma oM:V uF sF 9:=d7 (a9 (E (E (G LD))) (F (E (H LI)))) (I oL a4) (E (G Mf))
lemma oN:V zT sF 9:=Z (E (F (F LR))) gA
lemma oO:V CO wp 8:=Z (G (E (F LR))) eW
lemma oP:V tv FZ 8:=d7 (a9 (G (F (G LD))) (E (E (H LI)))) (I (b5 (H (E (F LR))) dD) a4) (G (H Mf))
lemma oQ:V zS Ik 8:=Z (F (E (F LR))) oP
lemma oR:V tv Ax 8:=d7 (a9 (G (F (G LD))) (F (F (G LF)))) (I (b5 (E (G (F LN))) dn) (I (b5 (E (G (F LN))) gw) a4)) (H (H Mf))
lemma oS:V Il sF 11:=j8 (c7 a6 (E (E (F LR))) (c0 (a9 (N (O (E (H LE)))) (G (G (F LI)))) (I (b5 (G (H (G LM))) oK) a4) (F (H Mf))) (c7 a8 (G (G (E LR))) (c0 (a9 (N (O (E (H LE)))) (G (G (F LI)))) (I (b5 (E (F (H LQ))) oK) a4) (E (H Mf))) (c7 b9 (H (G (E LR))) (c0 (a9 (N (O (E (H LE)))) (G (G (F LI)))) (I (b5 (F (F (F LM))) oK) a4) (G (F Mf))) (c7 cV (F (G (E LR))) (c0 (a9 (N (O (E (H LE)))) (H (G (F LI)))) (I (b5 (H (G (E LQ))) oK) (I (b5 (H (G (E LQ))) oM) (I (b5 (H (G (E LQ))) oN) (I eW (I oO a4))))) (H (F Mf))) (c7 cW (E (G (E LR))) (c0 (a9 (N (O (E (H LE)))) (F (G (F LI)))) (I (b5 (G (H (E LR))) oK) (I (b5 (G (H (E LR))) oM) (I (b5 (G (H (E LR))) mb) (I oQ a4)))) (F (F Mf))) (c7 cX (H (H (E LR))) (c0 (a9 (N (O (E (H LE)))) (E (G (F LI)))) (I (b5 (E (G (F LN))) oM) (I (b5 (E (G (F LN))) mb) (I (b5 (E (G (F LN))) d0) (I (b5 (E (G (F LN))) oN) (I oR a4))))) (E (F Mf))) (c0 (a9 (N (O (E (H LE)))) (G (H (F LI)))) (I mb (I d0 (I oN (I gy (I oL (I dS (I dY (I j3 (I lZ (I dL a4)))))))))) (G (E Mf)))))))))
lemma oT:V Iu sF 11:=Z (F (H (E LR))) oS
lemma oU:V Iv sF 12:=d7 (a9 (N (E (H LE))) (H (H (F LI)))) (I oT a4) (H (E Mf))
lemma oV:V Iv sJ 12:=Z (E (H (E LR))) oU
lemma oW:V Iz vm 12:=Z (G (F (E LR))) oU
lemma oX:V vH vU 11:=d7 (a9 (H (H (H LD))) (F (H (F LI)))) (I oG a4) (F (E Mf))
lemma oY:V vM Av 11:=Z (H (F (E LR))) oX
lemma oZ:V HV we 10:=d7 (a9 (O (O (F (H LE)))) (E (H (F LI)))) (I lC (I jX a4)) (E (E Mf))
lemma pa:V Il uD 10:=d7 (a9 (N (O (E (H LE)))) (G (F (F LI)))) (I jI (I ed a4)) (O (O (G Mg)))
lemma pb:V IC we 8:=Z (F (F (E LR))) dF
lemma pc:V ID vm 6:=Z (E (F (E LR))) dn
lemma pd:V IE we 6:=Z (G (E (E LR))) dn
lemma pe:V IF vm 6:=Z (H (E (E LR))) dn
lemma pf:V DG IG 10:=d7 (a9 (O (G (F LE))) (H (F (F LI)))) (I (b5 (F (E (E LR))) pb) (I (b5 (E (E (E LR))) em) (I (b5 (E (E (E LR))) pc) (I (b5 (F (E (E LR))) pd) (I (b5 (E (E (E LR))) pe) a4))))) (N (O (G Mg)))
lemma pg:V Dm IG 11:=d7 (a9 (F (F (E LD))) (F (F (F LI)))) (I pf a4) (N (G Mg))
lemma ph:V Ht vr 11:=Z (G (G (G LS))) ox
lemma pk:V vD we 9:=Z (H (G (G LS))) mx
lemma pl:V Ci An 8:=d7 (a9 (F (G (E LD))) (G (E (G LI)))) (I (b5 (H (H (H LN))) dD) a4) (G (H Mg))
lemma pm:V CP xI 8:=Z (F (G (G LS))) pl
lemma pn:V DM xR 8:=Z (E (G (G LS))) gM
lemma po:V IJ we 6:=Z (G (H (G LS))) dn
lemma pp:V Gu ts 6:=Z (H (H (G LS))) dn
lemma pt:V IK we 7:=Z (F (H (G LS))) dL
lemma pu:V IL a3 5:=Z (E (H (G LS))) du
lemma pv:V DP we 9:=j8 (c7 a6 (F (H (F LM))) (c0 (a9 (E (F (E LD))) (G (G (H LI)))) (I oa a4) (H (H Mg))) (c7 a8 (G (F (F LM))) (c0 (a9 (E (F (E LD))) (G (G (H LI)))) (I pm a4) (F (H Mg))) (c7 cP (E (F (F LM))) (c0 (a9 (E (F (E LD))) (H (G (H LI)))) (I pn a4) (E (H Mg))) (c7 cU (G (E (F LM))) (c0 (a9 (E (F (E LD))) (E (F (F LI)))) (I (b5 (G (F (G LS))) po) (I (b5 (F (E (E LL))) pp) a4)) (G (F Mg))) (c0 (a9 (E (F (E LD))) (G (E (F LI)))) (I pt (I po (I pd (I (b7 4079 kp) (I (b7 4079 jo) (I (b7 4079 oh) (I (b7 4079 pu) a4))))))) (H (F Mg)))))))
lemma pw:V IP we 8:=Z (H (F (G LS))) nK
lemma px:V IQ sO 8:=d7 (a9 (N (G (F LE))) (H (E (F LI)))) (I gq a4) (F (F Mg))
lemma py:V IS we 8:=Z (F (F (G LS))) px
lemma pA:V Hu we 12:=j8 (c7 b8 (H (F (F LM))) (t5 [] (b5 (F (F (F LM))) nO)) (c7 cU (G (E (F LM))) (t5 [b8] (b5 (F (E (E LL))) oo)) (c7 cY (E (F (G LS))) (t5 [cU,b8] (b5 (H (G (F LL))) oq)) (c7 a6 (F (H (F LM))) (c0 (a9 (N (O (G (H LE)))) (F (E (F LI)))) (I (b5 (G (E (G LS))) oZ) a4) (E (F Mg))) (c7 a8 (G (F (F LM))) (c0 (a9 (N (O (G (H LE)))) (E (E (F LI)))) (I (b5 (H (E (G LS))) pa) a4) (G (E Mg))) (c7 cP (E (F (F LM))) (c0 (a9 (N (O (G (H LE)))) (F (E (F LI)))) (I (b5 (F (E (G LS))) oZ) a4) (H (E Mg))) (c7 cW (E (E (G LS))) (c0 (a9 (N (O (G (H LE)))) (G (G (E LI)))) (I pg a4) (F (E Mg))) (c7 cX (G (G (H LS))) (c0 (a9 (N (O (G (H LE)))) (H (G (E LI)))) (I ph a4) (E (E Mg))) (c0 (a9 (N (O (G (H LE)))) (F (G (E LI)))) (I pk (I jX (I pv (I pb (I eR (I nK (I pw (I (b7 4079 jp) (I (b7 4079 kL) (I (b7 4079 fZ) (I py a4))))))))))) (O (G Mh)))))))))))
lemma pB:V zT ts 9:=d7 (a9 (E (G (F LD))) (E (G (E LI)))) (I ol a4) (N (G Mh))
lemma pC:V Il ts 10:=d7 (a9 (N (O (E (H LE)))) (G (H (E LI)))) (I pB (I dF a4)) (O (O (H Mh)))
lemma pD:V Jb wM 10:=Z (H (G (H LS))) pC
lemma pE:V Iv wM 11:=d7 (a9 (N (E (H LE))) (H (H (E LI)))) (I pD (I mI a4)) (N (O (H Mh)))
lemma pF:V Iv ts 11:=Z (F (G (H LS))) pE
lemma pG:V Iu uD 10:=Z (E (G (H LS))) pa
lemma pH:V Iv uD 11:=d7 (a9 (N (E (H LE))) (F (H (E LI)))) (I pG a4) (N (H Mh))
lemma pI:V Iv vm 11:=Z (G (H (H LS))) pH
lemma pJ:V Iv we 11:=d7 (a9 (N (E (H LE))) (E (H (E LI)))) (I gI a4) (O (F Mh))
lemma pK:V yY tA 10:=Z (H (H (H LS))) gS
lemma pL:V Iv tA 11:=d7 (a9 (N (E (H LE))) (G (F (E LI)))) (I pK a4) (N (F Mh))
lemma pM:V Iv sO 11:=Z (F (H (H LS))) pL
lemma pN:V De a3 7:=Z (E (H (H LS))) dz
lemma pO:V Ii a3 6:=Z (G (F (H LS))) kv
lemma pP:V uF a3 7:=d7 (a9 (E (E (G LD))) (H (F (E LI)))) (I pO a4) (O (O (E Mh)))
lemma pQ:V Ak a3 7:=Z (H (F (H LS))) pP
lemma pR:V vV a3 6:=Z (F (F (H LS))) fT
lemma pS:V vX a3 9:=d7 (a9 (F (H (H LD))) (F (F (E LI)))) (I pN (I pQ (I gc (I nC (I mW (I pR a4)))))) (N (O (E Mh)))
lemma pT:V Ai a3 9:=Z (E (F (H LS))) pS
lemma pU:V Jh a3 7:=d7 (a9 (O (O (H (F LE)))) (E (F (E LI)))) (I fX a4) (N (E Mh))
lemma pV:V Ji a3 7:=Z (G (E (H LS))) pU
lemma pW:V Iv a3 11:=j8 (c7 a6 (E (F (H LP))) (t5 [] pE) (c7 cU (H (E (H LP))) (t5 [a6] pF) (c7 a8 (G (E (H LP))) (t5 [cU,a6] pH) (c7 cV (E (E (H LP))) (t5w [a8,cU,a6] (by decide) oV) (c7 b8 (F (E (H LP))) (t5w [cV,a8,cU,a6] (by decide) oU) (c7 cW (H (E (H LS))) (t5 [b8,cV,a8,cU,a6] pI) (c7 b9 (G (G (F LP))) (t5 [cW,b8,cV,a8,cU,a6] pJ) (c7 cX (E (F (F LQ))) (t5 [b9,cW,b8,cV,a8,cU,a6] pM) (c0 (a9 (N (E (H LE))) (G (E (E LI)))) (I ny (I pT (I nE (I kG (I kM (I f0 (I kP (I nn (I pN (I nx (I pQ (I pV a4)))))))))))) (O (G Mi)))))))))))
lemma pX:V Iz a3 11:=Z (F (E (H LS))) pW
lemma pY:V uF sO 8:=Z (E (E (H LS))) nK
lemma pZ:V Il sO 10:=d7 (a9 (N (O (E (H LE)))) (H (E (E LI)))) (I pY (I dl (I gq (I (b7 3583 dz) (I eO a4))))) (N (G Mi))
lemma p3:V Jl sO 10:=Z (G (G (F LS))) pZ
lemma p4:V Jm sO 13:=j8 (c7 cU (E (F (H LN))) (c0 (a9 (N (O (H (F LE)))) (F (E (E LI)))) (I (b5 (H (H (H LN))) oo) a4) (O (O (H Mi)))) (c7 cV (G (E (H LN))) (c0 (a9 (N (O (H (F LE)))) (E (E (E LI)))) (I (b5 (H (E (H LN))) oV) a4) (N (O (H Mi)))) (c7 cW (H (G (F LS))) (c0 (a9 (N (O (H (F LE)))) (G (G (G LJ)))) (I (b5 (F (G (F LS))) oW) a4) (N (H Mi))) (c7 cY (E (G (F LS))) (c0 (a9 (N (O (H (F LE)))) (F (E (E LI)))) (I (b5 (G (H (F LS))) oq) a4) (O (O (F Mi)))) (c7 cZ (F (E (H LN))) (c0 (a9 (N (O (H (F LE)))) (H (G (G LJ)))) (I (b7 1535 nH) a4) (N (O (F Mi)))) (c7 a6 (E (E (H LN))) (c0 (a9 (N (O (H (F LE)))) (F (G (G LJ)))) (I oY a4) (N (F Mi))) (c7 a8 (H (G (F LN))) (c0 (a9 (N (O (H (F LE)))) (E (G (G LJ)))) (I oI a4) (O (O (E Mi)))) (c7 b8 (F (G (F LN))) (c0 (a9 (N (O (H (F LE)))) (F (E (E LI)))) (I (b5 (E (G (F LN))) nO) a4) (N (O (E Mi)))) (c7 b9 (H (H (F LS))) (c0 (a9 (N (O (H (F LE)))) (F (E (E LI)))) (I (b5 (F (H (F LS))) pA) a4) (N (E Mi))) (c0 (a9 (N (O (H (F LE)))) (G (H (G LJ)))) (I (b7 3583 pX) (I pZ (I p3 (I gS (I eQ (I oE a4)))))) (O (G Mj))))))))))))
lemma p5:V Am vm 11:=Z (E (H (F LS))) ei
lemma p6:V Bp Jw 8:=Z (G (F (F LS))) iX
lemma p7:V Jx Jw 8:=Z (H (F (F LS))) iX
lemma p8:V Jy Jw 8:=Z (F (F (F LS))) iX
lemma p9:V Jz vm 7:=Z (E (F (F LS))) lp
lemma qa:V JA vm 7:=Z (G (E (F LS))) lp
lemma qb:V JB Jw 11:=d7 (a9 (N (H (F LE))) (H (H (G LJ)))) (I p6 (I p7 (I p8 (I (b5 (H (E (F LS))) p9) (I (b5 (H (E (F LS))) qa) a4))))) (N (G Mj))
lemma qc:V JD sJ 5:=Z (F (E (F LS))) oc
lemma qd:V JE wp 8:=d7 (a9 (O (O (F (F LE)))) (F (H (G LJ)))) (I (b5 (E (H (E LL))) qc) a4) (O (H Mj))
lemma qe:V JE Ik 8:=Z (E (E (F LS))) qd
lemma qf:V CO Ik 8:=Z (G (G (E LS))) iX
lemma qg:V CR Ik 10:=d7 (a9 (F (H (E LD))) (E (H (G LJ)))) (I oQ (I qe (I qf a4))) (N (H Mj))
lemma qh:V Dl wA 10:=Z (H (G (E LS))) qg
lemma qi:V JH CE 11:=Z (F (G (E LS))) qb
lemma qj:V CR Cm 10:=Z (E (G (E LS))) qg
lemma qk:V wg vN 10:=Z (G (H (E LS))) ez
lemma ql:V DG ww 10:=Z (H (H (E LS))) fk
lemma qm:V JI Co 10:=Z (F (H (E LS))) nT
lemma qn:V uN HT 11:=d7 (a9 (G (G (H LD))) (G (F (F LF)))) (I ov a4) (O (F Mj))
lemma qo:V Am Go 11:=Z (E (H (E LS))) qn
lemma qp:V Jl wM 10:=Z (G (F (E LS))) pa
lemma qq:V HY tA 10:=Z (H (F (E LS))) oZ
lemma qr:V Dm JJ 11:=Z (F (F (E LS))) pg
lemma qs:V DG tA 9:=Z (E (F (E LS))) jX
lemma qt:V DP tA 9:=Z (G (E (E LS))) pv
lemma qu:V JK tA 8:=Z (H (E (E LS))) nK
lemma qv:V HG tA 8:=Z (F (E (E LS))) nK
lemma qw:V JL a3 8:=Z (E (E (E LS))) fZ
lemma qx:V JM tA 8:=Z (G (G (G LT))) px
lemma qy:V Hu tA 12:=j8 (c7 b8 (H (G (G LT))) (t5 [] (b5 (F (G (G LT))) nO)) (c7 cU (E (G (G LT))) (t5 [b8] (b5 (G (H (G LT))) oo)) (c7 cY (H (H (G LT))) (t5 [cU,b8] (b5 (F (H (G LT))) oq)) (c7 a6 (E (H (G LT))) (c0 (a9 (N (O (G (H LE)))) (G (F (G LJ)))) (I (b5 (G (F (G LT))) qp) a4) (N (F Mj))) (c7 a8 (H (F (G LT))) (c0 (a9 (N (O (G (H LE)))) (H (F (G LJ)))) (I (b5 (F (F (G LT))) qq) a4) (O (O (E Mj)))) (c7 b9 (E (F (G LT))) (c0 (a9 (N (O (G (H LE)))) (F (E (F LI)))) (I (b5 (F (E (G LS))) oZ) a4) (H (E Mg))) (c7 cV (G (E (G LT))) (c0 (a9 (N (O (G (H LE)))) (G (G (E LI)))) (I qr a4) (N (O (E Mj)))) (c7 cX (H (E (G LT))) (c0 (a9 (N (O (G (H LE)))) (F (F (G LJ)))) (I ox a4) (N (E Mj))) (c0 (a9 (N (O (G (H LE)))) (E (F (G LJ)))) (I mx (I qs (I qt (I dG (I gk (I qu (I qv (I (b7 4063 kt) (I (b7 4063 mh) (I (b7 4063 qw) (I qx a4))))))))))) (O (O (G Mk))))))))))))
lemma qz:V JS uD 10:=d7 (a9 (N (O (F (F LE)))) (G (E (G LJ)))) (I lV a4) (N (O (G Mk)))
lemma qA:V JU wM 10:=Z (F (E (G LT))) qz
lemma qB:V JV wM 11:=d7 (a9 (N (F (F LE))) (H (E (G LJ)))) (I qA a4) (N (G Mk))
lemma qC:V JV uD 11:=d7 (a9 (N (F (F LE))) (F (E (G LJ)))) (I (b7 4093 mG) a4) (G (H Mk))
lemma qD:V JV sF 12:=d7 (a9 (N (F (F LE))) (E (E (G LJ)))) (I mo a4) (H (H Mk))
lemma qE:V JZ we 10:=d7 (a9 (O (O (E (F LE)))) (G (G (H LJ)))) (I lC a4) (F (H Mk))
lemma qF:V JV we 11:=d7 (a9 (N (F (F LE))) (H (G (H LJ)))) (I qE a4) (E (H Mk))
lemma qG:V JZ tA 10:=d7 (a9 (O (O (E (F LE)))) (G (G (H LJ)))) (I mx a4) (O (O (F Mk)))
lemma qH:V JV tA 11:=d7 (a9 (N (F (F LE))) (H (G (H LJ)))) (I qG a4) (N (O (F Mk)))
lemma qI:V Bo ts 7:=Z (E (E (G LT))) jZ
lemma qJ:V JI ts 9:=d7 (a9 (N (O (E (F LE)))) (F (G (H LJ)))) (I on (I qI a4)) (N (F Mk))
lemma qK:V JZ ts 10:=d7 (a9 (O (O (E (F LE)))) (E (G (H LJ)))) (I la (I qJ a4)) (G (E Mk))
lemma qL:V J6 ts 10:=d7 (a9 (N (E (F LE))) (G (H (H LJ)))) (I lg (I qJ a4)) (H (E Mk))
lemma qM:V JV ts 11:=d7 (a9 (N (F (F LE))) (H (H (H LJ)))) (I qK (I qL a4)) (F (E Mk))
lemma qN:V wd sJ 7:=Z (G (G (H LT))) lK
lemma qO:V JI sJ 8:=d7 (a9 (N (O (E (F LE)))) (F (H (H LJ)))) (I qN a4) (E (E Mk))
lemma qP:V Kb a3 8:=Z (H (G (H LT))) ie
lemma qQ:V CK sJ 7:=Z (F (G (H LT))) jZ
lemma qR:V JZ sJ 10:=d7 (a9 (O (O (E (F LE)))) (E (H (H LJ)))) (I mq (I qO (I (b7 3967 qP) (I qQ a4)))) (O (G Ml))
lemma qS:V JV sJ 11:=d7 (a9 (N (F (F LE))) (G (F (H LJ)))) (I qR (I (b7 3967 mG) a4)) (N (G Ml))
lemma qT:V By sO 7:=Z (E (G (H LT))) jZ
lemma qU:V Ke sO 7:=Z (G (H (H LT))) jZ
lemma qV:V Kf sO 9:=d7 (a9 (O (O (G (E LE)))) (H (F (H LJ)))) (I eQ (I qT (I qU a4))) (O (O (H Ml)))
lemma qW:V JZ sO 10:=d7 (a9 (O (O (E (F LE)))) (F (F (H LJ)))) (I qV a4) (N (O (H Ml)))
lemma qX:V Kj sO 9:=Z (H (H (H LT))) qV
lemma qY:V J6 sO 10:=d7 (a9 (N (E (F LE))) (E (F (H LJ)))) (I qX a4) (N (H Ml))
lemma qZ:V JV sO 11:=d7 (a9 (N (F (F LE))) (H (H (H LJ)))) (I qW (I qY a4)) (O (O (F Ml)))
lemma q0:V CH sZ 8:=d7 (a9 (G (H (E LD))) (G (E (H LJ)))) (I dq a4) (N (O (F Ml)))
lemma q1:V Km sZ 8:=Z (F (H (H LT))) q0
lemma q2:V Kn a3 8:=Z (E (H (H LT))) kE
lemma q3:V JZ sZ 10:=d7 (a9 (O (O (E (F LE)))) (H (E (H LJ)))) (I mz (I (b7 3071 qP) (I q1 (I (b7 3071 q2) a4)))) (N (F Ml))
lemma ra:V JV sZ 11:=d7 (a9 (N (F (F LE))) (G (F (H LJ)))) (I q3 (I (b7 3071 mG) a4)) (O (O (E Ml)))
lemma rb:V Kp a3 7:=Z (G (F (H LT))) kT
lemma rc:V Kq a3 7:=Z (H (F (H LT))) jq
lemma rd:V Kr a3 7:=d7 (a9 (N (O (G (E LE)))) (F (E (H LJ)))) (I kJ (I fz a4)) (N (O (E Ml)))
lemma re:V Kt a3 7:=Z (F (F (H LT))) rd
lemma rf:V Kf a3 7:=d7 (a9 (O (O (G (E LE)))) (E (E (H LJ)))) (I mE a4) (N (E Ml))
lemma rg:V Kj a3 7:=Z (E (F (H LT))) rf
lemma rh:V JV a3 11:=j8 (c7 a6 (E (F (H LP))) (t5 [] qB) (c7 a8 (G (E (H LP))) (t5 [a6] qC) (c7 b8 (F (E (H LP))) (t5w [a8,a6] (by decide) qD) (c7 b9 (G (G (F LP))) (t5 [b8,a8,a6] qF) (c7 cP (G (E (F LQ))) (t5 [b9,b8,a8,a6] qH) (c7 cU (H (E (H LP))) (t5 [cP,b9,b8,a8,a6] qM) (c7 cV (E (E (H LP))) (t5 [cU,cP,b9,b8,a8,a6] qS) (c7 cX (E (F (F LQ))) (t5 [cV,cU,cP,b9,b8,a8,a6] qZ) (c7 cY (H (E (F LQ))) (t5 [cX,cV,cU,cP,b9,b8,a8,a6] ra) (c0 (a9 (N (F (F LE))) (G (G (F LJ)))) (I mG (I jj (I qP (I q2 (I rb (I rc (I jh (I re (I rf (I rg a4)))))))))) (G (G Mm))))))))))))
lemma ri:V Kw a3 11:=Z (G (E (H LT))) rh
lemma rj:V Kx a3 9:=Z (H (E (H LT))) js
lemma rk:V Ky AW 8:=Z (F (E (H LT))) hV
lemma rl:V Kp AW 8:=Z (E (E (H LT))) hV
lemma rm:V Kz AW 8:=Z (G (G (F LT))) ir
lemma rn:V C0 uD 10:=d7 (a9 (G (F (E LD))) (H (G (F LJ)))) (I jI a4) (H (G Mm))
lemma ro:V KB uD 11:=d7 (a9 (N (G (E LE))) (F (G (F LJ)))) (I rn (I qz a4)) (F (G Mm))
lemma rp:V KE uD 11:=Z (H (G (F LT))) ro
lemma rq:V Hu a3 11:=d7 (a9 (N (O (G (H LE)))) (E (G (F LJ)))) (I ky (I mG a4)) (E (G Mm))
lemma rr:V C5 sF 9:=d7 (a9 (H (F (E LD))) (G (H (F LJ)))) (I gy a4) (G (H Mm))
lemma rt:V KG wM 9:=Z (F (G (F LT))) rr
lemma ru:V KH wM 10:=d7 (a9 (O (O (H (E LE)))) (H (H (F LJ)))) (I rt a4) (H (H Mm))
lemma rv:V JZ wM 10:=d7 (a9 (O (O (E (F LE)))) (G (G (H LJ)))) (I lM a4) (F (H Mm))
lemma rx:V KJ wM 11:=d7 (a9 (N (O (H (E LE)))) (F (H (F LJ)))) (I ru (I rv a4)) (E (H Mm))
lemma ry:V KM uD 11:=Z (E (G (F LT))) rx
lemma rz:V KN uD 10:=d7 (a9 (N (H (E LE))) (E (H (F LJ)))) (I gA a4) (G (F Mm))
lemma rA:V KP uD 10:=Z (G (H (F LT))) rz
lemma rB:V Br uD 11:=d7 (a9 (H (F (F LD))) (G (F (F LJ)))) (I rA a4) (H (F Mm))
lemma rC:V KR sF 9:=Z (H (H (F LT))) rr
lemma rD:V KS sF 10:=d7 (a9 (O (O (F (E LE)))) (H (F (F LJ)))) (I rC a4) (F (F Mm))
lemma rE:V KU wM 10:=Z (F (H (F LT))) rD
lemma rF:V KV wM 11:=d7 (a9 (N (O (F (E LE)))) (F (F (F LJ)))) (I ru (I rE a4)) (E (F Mm))
lemma rG:V KX uD 11:=Z (E (H (F LT))) rF
lemma rH:V yO ts 10:=d7 (a9 (H (G (F LD))) (E (F (F LJ)))) (I fL (I dD (I eD (I (b7 4031 gf) (I (b7 4031 f1) a4))))) (G (E Mm))
lemma rI:V yY wM 10:=Z (G (F (F LT))) rH
lemma rJ:V EU wM 11:=d7 (a9 (O (G (G LE))) (G (E (F LJ)))) (I rI a4) (H (E Mm))
lemma rK:V KZ uD 11:=Z (H (F (F LT))) rJ
lemma rL:V EL wM 9:=Z (F (F (F LT))) lx
lemma rM:V K0 wM 10:=d7 (a9 (N (F (E LE))) (H (E (F LJ)))) (I rL (I oi a4)) (F (E Mm))
lemma rN:V GF vm 9:=Z (E (F (F LT))) lx
lemma rO:V K3 ts 7:=Z (G (E (F LT))) dq
lemma rP:V Hb ts 8:=d7 (a9 (O (O (G (H LE)))) (F (E (F LJ)))) (I rO a4) (E (E Mm))
lemma rQ:V Hb vm 8:=Z (H (E (F LT))) rP
lemma rR:V Hk vm 8:=Z (F (E (F LT))) mS
lemma rS:V Hl vm 8:=Z (E (E (F LT))) q0
lemma rT:V GG vm 10:=d7 (a9 (O (O (E (G LE)))) (E (E (F LJ)))) (I rN (I rQ (I rR (I rS a4)))) (G (G Mn))
lemma rU:V K6 wM 10:=Z (G (G (E LT))) rT
lemma rV:V K7 wM 11:=d7 (a9 (O (O (E (E LE)))) (G (G (E LJ)))) (I rM (I rU a4)) (H (G Mn))
lemma rW:V K7 uD 11:=Z (H (G (E LT))) rV
lemma rX:V K9 wM 11:=Z (F (G (E LT))) ro
lemma rY:V Bw wM 11:=Z (E (G (E LT))) rB
lemma rZ:V La wM 10:=Z (G (H (E LT))) rn
lemma r4:V HV ts 10:=d7 (a9 (O (O (F (H LE)))) (H (G (E LJ)))) (I la a4) (F (G Mn))
lemma sc:V uU ts 11:=d7 (a9 (H (G (H LD))) (F (G (E LJ)))) (I r4 a4) (E (G Mn))
lemma sd:V HV wM 10:=d7 (a9 (O (O (F (H LE)))) (E (G (E LJ)))) (I kh (I lM a4)) (G (H Mn))
lemma se:V uJ wM 9:=Z (H (H (E LT))) oM
lemma sf:V uN wM 10:=d7 (a9 (G (G (H LD))) (H (H (H LF)))) (I kh (I se a4)) (H (H Mn))
lemma sg:V uU wM 11:=d7 (a9 (H (G (H LD))) (G (H (E LJ)))) (I sd (I sf a4)) (F (H Mn))
lemma sh:V tH vm 9:=Z (F (H (E LT))) kh
lemma si:V HV vm 10:=d7 (a9 (O (O (F (H LE)))) (H (H (E LJ)))) (I sh a4) (E (H Mn))
lemma sj:V uU vm 11:=d7 (a9 (H (G (H LD))) (F (G (E LJ)))) (I si a4) (G (F Mn))
lemma sk:V IP sF 9:=Z (E (H (E LT))) oM
lemma sl:V HV sF 10:=d7 (a9 (O (O (F (H LE)))) (F (H (E LJ)))) (I sk (I kZ a4)) (H (F Mn))
lemma sn:V vM sF 10:=d7 (a9 (G (F (H LD))) (E (H (E LJ)))) (I kZ (I nh a4)) (F (F Mn))
lemma so:V uU sF 11:=d7 (a9 (H (G (H LD))) (G (F (E LJ)))) (I sl (I sn a4)) (E (F Mn))
lemma sp:V HV sO 10:=d7 (a9 (O (O (F (H LE)))) (H (G (E LJ)))) (I lD a4) (G (E Mn))
lemma sq:V uU sO 11:=d7 (a9 (H (G (H LD))) (F (G (E LJ)))) (I sp a4) (H (E Mn))
lemma sr:V uU we 11:=d7 (a9 (H (G (H LD))) (G (F (E LJ)))) (I oZ (I nl a4)) (F (E Mn))
lemma ss:V IP sZ 9:=Z (G (F (E LT))) ed
lemma st:V HV sZ 10:=d7 (a9 (O (O (F (H LE)))) (H (F (E LJ)))) (I ss a4) (E (E Mn))
lemma su:V uU sZ 11:=d7 (a9 (H (G (H LD))) (F (G (E LJ)))) (I st a4) (G Mo)
lemma sv:V Li tA 9:=Z (H (F (E LT))) lF
lemma sw:V HV tA 10:=d7 (a9 (O (O (F (H LE)))) (F (F (E LJ)))) (I sv (I dP a4)) (O (H Mo))
lemma sx:V uU tA 11:=d7 (a9 (H (G (H LD))) (G (H (E LJ)))) (I sw (I el a4)) (N (H Mo))
lemma sy:V uU yZ 11:=d7 (a9 (H (G (H LD))) (E (F (E LJ)))) (I gh a4) (O (F Mo))
lemma sA:V Lk a3 7:=d7 (a9 (N (O (E (E LE)))) (G (E (E LJ)))) (I kp (I lL a4)) (N (F Mo))
lemma sB:V uU a3 11:=j8 (c7 cU (H (E (H LP))) (t5 [] sc) (c7 cV (E (E (H LP))) (t5w [cU] (by decide) ej) (c7 a6 (E (F (H LP))) (t5 [cV,cU] sg) (c7 cW (H (E (H LS))) (t5 [a6,cV,cU] sj) (c7 b8 (F (E (H LP))) (t5 [cW,a6,cV,cU] so) (c7 cX (E (F (F LQ))) (t5 [b8,cW,a6,cV,cU] sq) (c7 b9 (G (G (F LP))) (t5 [cX,b8,cW,a6,cV,cU] sr) (c7 cY (H (E (F LQ))) (t5 [b9,cX,b8,cW,a6,cV,cU] su) (c7 cP (G (E (F LQ))) (t5 [cY,b9,cX,b8,cW,a6,cV,cU] sx) (c7 cZ (F (F (E LT))) (t5 [cP,cY,b9,cX,b8,cW,a6,cV,cU] sy) (c0 (a9 (H (G (H LD))) (H (E (E LJ)))) (I kP (I dB (I dN (I kY (I nG (I nA (I rd (I sA a4)))))))) (O (E Mo)))))))))))))
lemma sC:V zP a3 11:=Z (E (F (E LT))) sB
lemma sD:V wg a3 8:=d7 (a9 (E (H (H LD))) (F (E (E LJ)))) (I dB (I kY a4)) (N (E Mo))
lemma Mp:U c9 y4 14 y4:=i1 h9 i2 (G (E (E LT))) gu
lemma Mq:U c9 AD 14 AD:=i1 h9 i2 (H (E (E LT))) hI
lemma Mr:U c9 vS 14 vS:=i1 h9 i2 (F (E (E LT))) eL
abbrev Mt:=l6 c9 g4 Lq Lo
abbrev Mu:List g7:=[⟨0,Nat.sub 0x15ad6b5ad6949ce739ce52 (f7 Mt),Mt⟩]
set_option maxHeartbeats 0 in
lemma Mv:Mu.all (w7 c9 g4 Jo Lp Lr 14)=true:=by decide +kernel
lemma Ms:U c9 Lo 14 Lo:=x4 (a9 (N (E (E LE))) (E (E (E LJ)))) (I (b5 (E (E (E LT))) im) (I (b5 (E (E (E LT))) io) (I (b5 (E (E (E LT))) iy) (I (b5 (E (E (E LT))) iz) (I (b5 (E (E (E LT))) iE) (I (b5 (E (E (E LT))) iH) (I (b5 (E (E (E LT))) iP) (I (b5 (E (E (E LT))) jg) (I (b7 2043 jk) (I (b7 2043 jt) (I (b5 (E (E (E LT))) iI) (I (b5 (E (E (E LT))) iJ) (I (b5 (O (G (G LU))) jv) (I (b5 (E (E (E LT))) jw) (I (b5 (E (E (E LT))) jx) (I (b5 (E (E (E LT))) it) (I (b5 (O (G (G LU))) jy) a4))))))))))))))))) Mv
lemma Mw:U c9 Dd 14 Dd:=i1 h9 i2 (N (G (G LU))) jF
lemma Mx:U c9 Dj 14 Dj:=i1 h9 i2 (O (O (H (G LU)))) jG
abbrev Mz:=l6 c9 g4 Ls yZ
abbrev MA:List g7:=[⟨0,Nat.sub 0x15ad6b5a525294ab3 (f7 Mz),Mz⟩]
abbrev MC:=MA.flatMap (fun s=>u9 c9 Lp Lu 13 (true,s))
abbrev MD:=Fu c9 g4 Jo Lp Lu 13
set_option maxHeartbeats 0 in
lemma ME:(MC.take 2).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MF:((MC.drop 2).take 2).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MG:((MC.drop 4).take 1).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MH:((MC.drop 5).take 1).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MI:((MC.drop 6).take 3).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MJ:((MC.drop 9).take 8).all MD=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma MK:(MC.drop 17).all MD=true:=by decide +kernel
lemma ML:MC.all MD=true:=Xz ME (y6 MF (y6 MG (y6 MH (y6 MI (y6 MJ MK)))))
set_option maxHeartbeats 0 in
lemma MB:MA.all (w7 c9 g4 Jo Lp Lu 14)=true:=Eg c9 g4 Jo Lp Lu 11 MA (by decide +kernel) ML
lemma My:U c9 yZ 14 yZ:=x4 (a9 (N (E (E LE))) (G LK)) (I jH (I jy (I (b7 2047 kQ) (I kX (I (b7 2047 nH) (I (b7 2047 nI) (I (b7 2047 jt) (I (b7 2047 jk) (I jv (I (b7 2047 f0) (I (b7 2047 kM) (I nL (I nM a4))))))))))))) MB
lemma MM:U c9 wr 14 wr:=i1 h9 i2 (N (O (H (G LU)))) fl
lemma MN:U c9 vq 14 vq:=i1 h9 i2 (N (H (G LU))) ez
lemma MO:U c9 Lv 14 Lv:=i1 h9 i2 (O (O (F (G LU)))) (b5 (N (O (F (G LU)))) nO)
lemma MP:U c9 Cq 14 Cq:=i1 h9 i2 (N (F (G LU))) nU
lemma MQ:U c9 wu 14 wu:=i1 h9 i2 (O (O (E (G LU)))) (b5 (N (O (E (G LU)))) oq)
lemma MR:U c9 HT 14 HT:=i1 h9 i2 (N (E (G LU))) ow
lemma MS:U c9 sZ 14 sZ:=i1 h9 i2 (O (G (H LU))) oq
lemma MT:U c9 wl 14 wl:=i1 h9 i2 (N (G (H LU))) ox
lemma MU:U c9 vr 14 vr:=i1 h9 i2 (O (O (H (H LU)))) oz
lemma MV:U c9 Ax 14 Ax:=i1 h9 i2 (N (O (H (H LU)))) (b5 (E (G (F LN))) nO)
lemma MW:U c9 HZ 14 HZ:=i1 h9 i2 (N (H (H LU))) oD
lemma MX:U c9 vU 14 vU:=i1 h9 i2 (O (O (F (H LU)))) oH
lemma MY:U c9 Av 14 Av:=i1 h9 i2 (N (O (F (H LU)))) oJ
lemma MZ:U c9 sO 14 sO:=i1 h9 i2 (N (F (H LU))) p4
lemma M0:U c9 wc 14 wc:=i1 h9 i2 (O (O (E (H LU)))) (b5 (N (O (E (H LU)))) p5)
lemma M1:U c9 IG 14 IG:=i1 h9 i2 (N (E (H LU))) (b5 (E (E (E LR))) p5)
lemma M2:U c9 Ik 14 Ik:=i1 h9 i2 (O (G (F LU))) (b5 (G (H (E LR))) nO)
lemma M3:U c9 Jw 14 Jw:=i1 h9 i2 (N (G (F LU))) qb
lemma M4:U c9 vn 14 vn:=i1 h9 i2 (O (O (H (F LU)))) (b5 (G (E (H LL))) p5)
lemma M5:U c9 wA 14 wA:=i1 h9 i2 (N (O (H (F LU)))) qh
lemma M6:U c9 vm 14 vm:=i1 h9 i2 (N (H (F LU))) p5
lemma Na:U c9 JJ 14 JJ:=i1 h9 i2 (O (O (F (F LU)))) (b5 (N (O (F (F LU)))) ei)
lemma Nb:U c9 yW 14 yW:=i1 h9 i2 (N (F (F LU))) (b5 (F (E (F LM))) ei)
lemma Nc:U c9 wp 14 wp:=i1 h9 i2 (O (O (E (F LU)))) (b5 (H (G (E LQ))) nO)
lemma Nd:U c9 CE 14 CE:=i1 h9 i2 (N (O (E (F LU)))) qi
lemma Nf:U c9 Cm 14 Cm:=i1 h9 i2 (N (E (F LU))) qj
lemma Ng:U c9 xC 14 xC:=i1 h9 i2 (O (O (G (E LU)))) (b5 (F (H (H LM))) ei)
lemma Nh:U c9 sJ 14 sJ:=i1 h9 i2 (N (O (G (E LU)))) ei
lemma Ni:U c9 vN 14 vN:=i1 h9 i2 (N (G (E LU))) qk
lemma Nj:U c9 ww 14 ww:=i1 h9 i2 (O (O (H (E LU)))) ql
lemma Nk:U c9 vO 14 vO:=i1 h9 i2 (N (O (H (E LU)))) (b5 (H (F (F LL))) nO)
lemma Nl:U c9 Co 14 Co:=i1 h9 i2 (N (H (E LU))) qm
lemma Nm:U c9 Go 14 Go:=i1 h9 i2 (O (O (F (E LU)))) qo
lemma Nn:U c9 FZ 14 FZ:=i1 h9 i2 (N (O (F (E LU)))) (b5 (H (E (F LR))) oo)
lemma No:U c9 ts 14 ts:=i1 h9 i2 (N (F (E LU))) oo
lemma Np:U c9 tA 14 tA:=i1 h9 i2 (O (O (E (E LU)))) qy
lemma Nq:U c9 we 14 we:=i1 h9 i2 (N (O (E (E LU)))) pA
lemma Nr:U c9 sF 14 sF:=i1 h9 i2 (N (E (E LU))) nO
abbrev Nt:=l6 c9 g4 Lw AW
abbrev Nu:List g7:=[⟨0,Nat.sub 0x56b5ad6b5ad6b5ad2939ce739ca52 (f7 Nt),Nt⟩]
abbrev Nw:=Nu.flatMap (fun s=>u9 c9 Lp Lx 13 (true,s))
abbrev Nx:=Fu c9 g4 Jo Lp Lx 13
set_option maxHeartbeats 0 in
lemma Ny:(Nw.take 1).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nz:((Nw.drop 1).take 1).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NA:((Nw.drop 2).take 1).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NB:((Nw.drop 3).take 4).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NC:((Nw.drop 7).take 3).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ND:((Nw.drop 10).take 3).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NE:((Nw.drop 13).take 3).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NF:((Nw.drop 16).take 4).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NH:((Nw.drop 20).take 1).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NI:((Nw.drop 21).take 1).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NJ:((Nw.drop 22).take 3).all Nx=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NK:(Nw.drop 25).all Nx=true:=by decide +kernel
lemma NL:Nw.all Nx=true:=Xz Ny (y6 Nz (y6 NA (y6 NB (y6 NC (y6 ND (y6 NE (y6 NF (y6 NH (y6 NI (y6 NJ NK))))))))))
set_option maxHeartbeats 0 in
lemma Nv:Nu.all (w7 c9 g4 Jo Lp Lx 14)=true:=Eg c9 g4 Jo Lp Lx 11 Nu (by decide +kernel) NL
lemma Ns:U c9 AW 14 AW:=x4 (a9 (N (E (E LE))) (H LK)) (I im (I io (I (b7 4091 ri) (I iy (I iz (I iE (I iH (I iP (I jg (I (b7 4091 rj) (I (b7 4091 jt) (I ir (I (b7 4091 ie) (I jw (I (b7 4091 ig) (I iI (I jx (I rk (I hW (I (b7 4091 jc) (I (b7 4091 qP) (I rl (I rm a4))))))))))))))))))))))) Nv
abbrev NN:=l6 c9 g4 Ly uD
abbrev NO:List g7:=[⟨0,Nat.sub Lz (f7 NN),NN⟩]
abbrev NQ:=NO.flatMap (fun s=>u9 c9 Lp GB 13 (true,s))
abbrev NR:=Fu c9 g4 Jo Lp GB 13
set_option maxHeartbeats 0 in
lemma NS:(NQ.take 1).all NR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NT:((NQ.drop 1).take 5).all NR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NU:((NQ.drop 6).take 4).all NR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NV:((NQ.drop 10).take 1).all NR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NW:((NQ.drop 11).take 5).all NR=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma NX:(NQ.drop 16).all NR=true:=by decide +kernel
lemma NY:NQ.all NR=true:=Xz NS (y6 NT (y6 NU (y6 NV (y6 NW NX))))
set_option maxHeartbeats 0 in
lemma NP:NO.all (w7 c9 g4 Jo Lp GB 14)=true:=Eg c9 g4 Jo Lp GB 11 NO (by decide +kernel) NY
lemma NM:U c9 uD 14 uD:=x4 (a9 (N (E (E LE))) (F LK)) (I rp (I (b7 4093 rq) (I ry (I rB (I rG (I rK (I (b7 4093 nI) (I (b7 4093 pW) (I (b7 4093 pX) (I rW (I (b7 4093 rh) (I rn a4)))))))))))) NP
abbrev Oa:=l6 c9 g4 LA wM
abbrev Ob:List g7:=[⟨0,Nat.sub Lz (f7 Oa),Oa⟩]
abbrev Od:=Ob.flatMap (fun s=>u9 c9 Lp GB 13 (true,s))
abbrev Oe:=Fu c9 g4 Jo Lp GB 13
set_option maxHeartbeats 0 in
lemma Of:(Od.take 4).all Oe=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Og:((Od.drop 4).take 4).all Oe=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oh:((Od.drop 8).take 3).all Oe=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oi:((Od.drop 11).take 3).all Oe=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oj:((Od.drop 14).take 2).all Oe=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ok:(Od.drop 16).all Oe=true:=by decide +kernel
lemma Ol:Od.all Oe=true:=Xz Of (y6 Og (y6 Oh (y6 Oi (y6 Oj Ok))))
set_option maxHeartbeats 0 in
lemma Oc:Ob.all (w7 c9 g4 Jo Lp GB 14)=true:=Eg c9 g4 Jo Lp GB 11 Ob (by decide +kernel) Ol
lemma NZ:U c9 wM 14 wM:=x4 (a9 (N (E (E LE))) (O (E LK))) (I (b7 4094 rq) (I rx (I rJ (I rF (I rX (I rY (I (b7 4094 nH) (I (b7 4094 pW) (I (b7 4094 pX) (I rV (I (b7 4094 ri) (I rZ a4)))))))))))) Oc
abbrev On:=l6 c9 g4 LB a3
abbrev Oo:List g7:=[⟨0,Nat.sub 0x2b5ad6b5ad6b5ad6b494a5294a52 (f7 On),On⟩]
abbrev Oq:=Oo.flatMap (fun s=>u9 c9 Lp LC 13 (true,s))
abbrev Os:=Fu c9 g4 Jo Lp LC 13
set_option maxHeartbeats 0 in
lemma Ot:(Oq.take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ou:((Oq.drop 1).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ov:((Oq.drop 2).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ow:((Oq.drop 3).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ox:((Oq.drop 4).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oy:((Oq.drop 5).take 5).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oz:((Oq.drop 10).take 3).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OA:((Oq.drop 13).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OB:((Oq.drop 14).take 2).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OC:((Oq.drop 16).take 2).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OD:((Oq.drop 18).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OE:((Oq.drop 19).take 2).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OF:((Oq.drop 21).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OG:((Oq.drop 22).take 5).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OH:((Oq.drop 27).take 2).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OI:((Oq.drop 29).take 4).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OJ:((Oq.drop 33).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OK:((Oq.drop 34).take 1).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OL:((Oq.drop 35).take 3).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OM:((Oq.drop 38).take 5).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ON:((Oq.drop 43).take 6).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OO:((Oq.drop 49).take 2).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OP:((Oq.drop 51).take 5).all Os=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma OQ:(Oq.drop 56).all Os=true:=by decide +kernel
lemma OR:Oq.all Os=true:=Xz Ot (y6 Ou (y6 Ov (y6 Ow (y6 Ox (y6 Oy (y6 Oz (y6 OA (y6 OB (y6 OC (y6 OD (y6 OE (y6 OF (y6 OG (y6 OH (y6 OI (y6 OJ (y6 OK (y6 OL (y6 OM (y6 ON (y6 OO (y6 OP OQ))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma Op:Oo.all (w7 c9 g4 Jo Lp LC 14)=true:=Eg c9 g4 Jo Lp LC 11 Oo (by decide +kernel) OR
lemma Om:U c9 a3 14 a3:=x4 (a9 (N (E (E LE))) (N (E LK))) (I rq (I kQ (I nH (I nI (I pW (I pX (I sB (I sC (I jk (I jp (I fZ (I ie (I nz (I ig (I kt (I ks (I jc (I mh (I qP (I sD (I qw (I kM a4)))))))))))))))))))))) Op
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 Jo Lp 0 0 14 []=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:(u7 Lp 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I Mp (I Mq (I Mr (I Ms (I Mw (I Mx (I My (I MM (I MN (I MO (I MP (I MQ (I MR (I MS (I MT (I MU (I MV (I MW (I MX (I MY (I MZ (I M0 (I M1 (I M2 (I M3 (I M4 (I M5 (I M6 (I Na (I Nb (I Nc (I Nd (I Nf (I Ng (I Nh (I Ni (I Nj (I Nk (I Nl (I Nm (I Nn (I No (I Np (I Nq (I Nr (I Ns (I NM (I NZ (I Om a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19415170293:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (19415170293:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124969__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[11,10]⟩,⟨.or,[8,1]⟩,⟨.or,[7,0]⟩,⟨.or,[12,6]⟩,⟨.or,[10,14]⟩,⟨.or,[9,13]⟩,⟨.or,[13,6]⟩,⟨.or,[15,3]⟩,⟨.or,[16,4]⟩,⟨.or,[18,5]⟩,⟨.or,[17,14]⟩,⟨.and,[21,20]⟩,⟨.and,[22,19]⟩,⟨.or,[23,24]⟩,⟨.or,[2,25]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124969__k15_aux
open PEqualNP.Outside.V_meta_124969__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124969__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19415170293 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19415170293 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
