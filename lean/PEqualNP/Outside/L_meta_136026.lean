import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker theory adapted from open-goat/pequalnp-proofs pull request #139811
   (V_meta_124867__k14.lean) by artemkolmykov. Namespace, row constants and projection plan changed. -/

namespace PEqualNP.Outside.L_meta_136026_aux
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma gkey_comm (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
  unfold gkey
  cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
  · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    omega
  · simp
  · simp
  · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    subst this; simp
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 12) (hb : rb ≤ 12) (ha' : ra' ≤ 12) (hb' : rb' ≤ 12)
    (he : gkey ra rb d = gkey ra' rb' d') : d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
  unfold gkey at he
  cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
  all_goals first
    | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 := Nat.le_of_ble_eq_true h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | omega
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveL R lb m T k t (insert (a ^^^ m) U) →
      LiveL R lb m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q t (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht2
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl (by omega) fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht2]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl (by omega) fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, (hu.kill hn hc hs).mono le_rfl (Nat.le_succ t) subset_rfl⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q 0 (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 683
def AA : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffef 60) 0xfffbfffeffffbff) 60) 0xfeffffbfffeffff) 60) 0xbfffeffffbfffef) 60) 0xfffbfffeffffbff) 60) 0xfeffffbfffeffff) 60) 0xbfffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe)
def HX : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000100001 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100000)
def HY : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400010 60) 0x400010000400) 60) 0x10000400010000) 60) 0x400010000400010) 60) 0x400010000400) 60) 0x10000400010000) 60) 0x400000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def badPol (l o : Nat) (w : W) : Bool :=
  (fun u => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def anyBadPol (l o : Nat) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (badPol l o w)) v
def twoBadPol (l o : Nat) (v : List W) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => false)
    (fun w _ ih seen => Bool.rec (motive := fun _ => Bool) (ih seen) (Bool.rec (motive := fun _ => Bool) (ih true) true seen) (badPol l o w)) v
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star))
          (F 1)
          (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst d l v) v false) d))
        false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v []))
      false
      (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst d l v) v) d))
    (Nat.beq n e)) v.length
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(0, 20), (20, 40), (40, 60), (60, 80), (80, 100), (100, 120), (120, 140), (140, 160), (160, 180), (180, 200), (200, 220), (220, 240), (240, 260), (260, 280), (280, 300), (300, 320), (320, 340)]
def segsY : List (ℕ × ℕ) := [(340, 358), (358, 376), (376, 394), (394, 412), (412, 430), (430, 448), (448, 466), (466, 484), (484, 502), (502, 520), (520, 538), (538, 556), (556, 574), (574, 592), (592, 610), (610, 628), (628, 646), (646, 664), (664, 682)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    feasible (pos' t) l (k + 1 - t) v = true := by
  have hl := hm.1
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have hsz := hm.size
  have hcard := hs.rep.card
  have hle : v.length ≤ k + 1 - t := by omega
  simp only [feasible, Nat.ble_eq_true_of_le hle, hcov, Bool.and_self]
omit X in
lemma badPol_spec {l o : ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) {w : W} (hw : w ∈ v)
    (ho : o = wst true l v) (hb : badPol l o w = true) :
    ∃ i j, l.testBit i = true ∧ l.testBit j = true ∧ Uq NN true S w.s i ∧ Uq NN true S w.s j ∧ w.s.testBit i ≠ w.s.testBit j := by
  subst ho
  unfold badPol at hb
  dsimp only at hb
  rw [bR, bR] at hb
  generalize hu : Nat.land (sp true l w.s) (wst true l v) = u at hb
  cases h0 : Nat.beq (Nat.land u w.s) 0 with
  | true => rw [h0] at hb; simp at hb
  | false =>
    cases h1 : Nat.beq (Nat.land u w.s) u with
    | true => rw [h0, h1] at hb; simp at hb
    | false =>
      have hne0 : (u &&& w.s) ≠ 0 := fun e => by rw [nl, e] at h0; simp at h0
      have hneu : (u &&& w.s) ≠ u := fun e => by rw [nl, e] at h1; simp at h1
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne0
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      have hne2 : ∃ j, (u &&& w.s).testBit j ≠ u.testBit j := by
        by_contra hc; push Not at hc; exact hneu (Nat.eq_of_testBit_eq hc)
      obtain ⟨j, hj⟩ := hne2
      rw [Nat.testBit_and] at hj
      have huj : u.testBit j = true := by
        cases h : u.testBit j <;> simp [h] at hj ⊢
      have hwj : w.s.testBit j = false := by
        cases h : w.s.testBit j <;> simp [h, huj] at hj ⊢
      subst hu
      obtain ⟨li, ui⟩ := uq_of hr hw hi.1
      obtain ⟨lj, uj⟩ := uq_of hr hw huj
      exact ⟨i, j, li, lj, ui, uj, by rw [hi.2, hwj]; decide⟩
omit X in
lemma anyBadPol_true {l o : ℕ} : ∀ {v : List W}, anyBadPol l o v = true → ∃ w ∈ v, badPol l o w = true
  | [], h => by simp [anyBadPol] at h
  | w :: v, h => by
    change (Bool.rec (motive := fun _ => Bool) (anyBadPol l o v) true (badPol l o w) : Bool) = true at h
    rw [bR] at h
    cases hb : badPol l o w with
    | true => exact ⟨w, by simp, hb⟩
    | false =>
      rw [hb, Bool.cond_false] at h
      obtain ⟨w', hw', h'⟩ := anyBadPol_true h
      exact ⟨w', by simp [hw'], h'⟩
omit X in
lemma twoBadPol_true_aux {l o : ℕ} : ∀ {v : List W} {seen : Bool}, twoBadPol l o v seen = true →
    (seen = true ∧ ∃ w ∈ v, badPol l o w = true) ∨
    (∃ w1 w2, [w1, w2].Sublist v ∧ badPol l o w1 = true ∧ badPol l o w2 = true)
  | [], _, h => by simp [twoBadPol] at h
  | w :: v, seen, h => by
    change (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v seen) (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v true) true seen) (badPol l o w) : Bool) = true at h
    rw [bR, bR] at h
    cases hb : badPol l o w with
    | false =>
      rw [hb, Bool.cond_false] at h
      rcases twoBadPol_true_aux h with ⟨hs, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
      · exact Or.inl ⟨hs, w', by simp [hw'], h'⟩
      · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
    | true =>
      rw [hb, Bool.cond_true] at h
      cases seen with
      | true => exact Or.inl ⟨rfl, w, by simp, hb⟩
      | false =>
        rw [Bool.cond_false] at h
        rcases twoBadPol_true_aux h with ⟨_, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
        · exact Or.inr ⟨w, w', (List.singleton_sublist.2 hw').cons_cons w, hb, h'⟩
        · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
lemma anyBadPol_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) (htp : pos' t = true) : anyBadPol l (wst (pos' t) l r) r = false := by
  cases h : anyBadPol l (wst (pos' t) l r) r with
  | false => rfl
  | true =>
    exfalso
    rw [htp] at h
    obtain ⟨w, hw, hbp⟩ := anyBadPol_true h
    obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hr.rep hw rfl hbp
    have hs := hm.size
    have hcard := hr.rep.card
    have htight : S.card + t = k' + 1 := by omega
    exact hne (polar hm.1 hm.2 htight (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w, hw, rfl⟩) ui uj)
lemma nk_pol_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (htp : pos' t = true) (h2 : twoBadPol l (wst (pos' t) l v) v false = true) : NK R m T k' t S := by
  rw [htp] at h2
  have htwo : ∃ w1 w2, [w1, w2].Sublist v ∧ badPol l (wst true l v) w1 = true ∧ badPol l (wst true l v) w2 = true := by
    rcases twoBadPol_true_aux h2 with ⟨hc, _⟩ | h
    · simp at hc
    · exact h
  obtain ⟨w1, w2, hsub, hb1, hb2⟩ := htwo
  have hw1 : w1 ∈ v := hsub.subset (by simp)
  have hw2 : w2 ∈ v := hsub.subset (by simp)
  have hne12 : w1.s ≠ w2.s := by
    have hne : w1 ≠ w2 := by have := hs.rep.nodup.sublist hsub; simpa using this
    exact fun e => hne (hs.rep.inj hw1 hw2 e)
  have av : ∀ a : ℕ, ∃ p ∈ S, p ≠ a ∧ ∃ i j, Lg NN m T i ∧ Lg NN m T j ∧ Uq NN true S p i ∧ Uq NN true S p j ∧ p.testBit i ≠ p.testBit j := by
    intro a
    by_cases h1 : w1.s = a
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw2 rfl hb2
      exact ⟨w2.s, hs.rep.mem.2 ⟨w2, hw2, rfl⟩, fun e => hne12 (h1.trans e.symm), i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw1 rfl hb1
      exact ⟨w1.s, hs.rep.mem.2 ⟨w1, hw1, rfl⟩, h1, i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    have hmin := hb.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    have htight : (insert (op d a b) U).card + t = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := bi_uq2 (Or.inl rfl) hl li hp (fun e => absurd e hpa) (fun _ => hbU) ui
    have vj := bi_uq2 (Or.inl rfl) hl lj hp (fun e => absurd e hpa) (fun _ => hbU) uj
    have hpol := polar hl hmin.2 htight li lj (phi_mem (g := op d a b) hp) vi vj
    rw [pol_phi hab ui vi, pol_phi hab uj vj] at hpol
    exact hne hpol
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    have hmin := hu.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS] at hx
    have htight : (insert (a ^^^ m) U).card + t0 = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := un_uq2 li (fun e => absurd e hpa) hp ui
    have vj := un_uq2 lj (fun e => absurd e hpa) hp uj
    simp only [hpa, if_false] at vi vj
    have mp : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    exact hne (polar hl hmin.2 htight li lj mp vi vj)
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then
        (bif (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) then false else
          (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0))
      else
        (bif Nat.beq (v.length + 1) (k + 1 - t) then
          (bif bip l (wst (pos' t) l v) v [] then false else
            (bif (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) then F 1 else
              (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)))
        else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star))
            (F 1)
            (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst (pos' t) l v) v false) (pos' t)))
          false (bip l (wst (pos' t) l v) v []))
        (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v []))
        false
        (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst (pos' t) l v) v) (pos' t)))
      (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hbp : (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) = false := by
      cases htp : pos' t with
      | false => rfl
      | true => simpa [htp] using anyBadPol_ok X hs hm hk (by omega) htp
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hbp, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases hp2 : (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) with
      | true =>
        have htp : pos' t = true := by
          cases h : pos' t <;> simp [h] at hp2 ⊢
        have h2t : twoBadPol l (wst (pos' t) l v) v false = true := by simpa [htp] using hp2
        exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2]; rfl, Or.inr ⟨rfl, by omega, nk_pol_ok X hs hm (by omega) htp h2t⟩⟩
      | false =>
        cases h3 : flk l (wst (pos' t) l v) v star with
        | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inl rfl⟩
        | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ ((hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol).mono le_rfl (Nat.le_succ t) subset_rfl)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_136026_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_136026_aux.X → L_meta_136026_aux.X → Bool) → List L_meta_136026_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_136026_aux.X → L_meta_136026_aux.X → Bool) → List L_meta_136026_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_136026_aux.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t z v S h hs _ k' hk hm
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs hm hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k t Q := hl.sol.mono le_rfl le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hlb,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
      · have har : Al R d0 a b := by
          by_contra hc; simp only [Al, not_or] at hc; exact hW hc
        exact Or.inl (.bi hab har h)
    · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
          ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
            LiveL R (gkey (R a1) (R b1) d1 + 1) m T k1 t S1' := by
        intro hal_next
        set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this
          rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z
          by_cases hz : z = o
          · subst hz
            simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi hab hal_next ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
        · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
          rw [e1]
          exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
        · exfalso
          obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
          · have e1a : a = x := hRinj a x hW.1 e1'
            have e2b : b = y := hRinj b y hW.2 e2'
            subst e1a e2b
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr hgt)))
      · have har : R a = 0 ∨ R b = 0 := by
          by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_136026_aux.X → L_meta_136026_aux.X → Bool) → List L_meta_136026_aux.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, ewa⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, ewb⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb (by rw [ewa, ewb]; exact hb.1) (by rw [hcod wa hwa, ewa]; exact ha) (by rw [hcod wb hwb, ewb]; exact hb')
    obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toZ0 hy) hb hl1.toZ0
      (fun w1 w2 hw1 hw2 ew1 ew2 => by
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        rw [hcod w1 hw1, hcod w2 hw2, ewa, ewb]; exact hlb)
      (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
        subst hxs
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        exact hg2 h hp) hg1
    have hwa' : wa = a' := hs.rep.inj hwa ha' (ewa.trans ea'.symm)
    have hwb' : wb = c' := hs.rep.inj hwb hc' (ewb.trans ec'.symm)
    rw [← hwa', ← hwb', hcod wa hwa, hcod wb hwb, ewa, ewb] at hf
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_136026_aux.X.s e))
end sound
def rawP : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdffff0 60) 0x300003000030) 60) 0x300003000030) 60) 0x300003000030) 60) 0x300003000030) 60) 0x300003000030) 60) 0x3000030001e0) 60) 0x78001e0007800) 60) 0x1e00078001e0007) 60) 0x8001e00078001e0) 60) 0x78001e0007800) 60) 0x1e00078001e0007) 60) 0x8001e0000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xffffe) 60) 0xffffeffffeffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fff 60) 0xdffff0000000000) 60) 0x1c0001c0001c0) 60) 0x1c0001c0001c0) 60) 0x1c0001c0001c0) 60) 0x1c0001c0001c0) 60) 0x1c0001c0001c0) 60) 0x1c0001c000e00) 60) 0x38000e00038000) 60) 0xe00038000e00038) 60) 0xe00038000e00) 60) 0x38000e00038000) 60) 0xe00038000e00038) 60) 0xe00000000000) 60) 0x0) 60) 0x0) 60) 0xffffe) 60) 0xffffeffffe00000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdff 60) 0xff7fffc00000000) 60) 0x0) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x7000000000000) 60) 0x0) 60) 0xffffe) 60) 0xffffeffffe00000) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7 60) 0xfffdffff0000000) 60) 0x0) 60) 0x0) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f00008000) 60) 0x200008000200008) 60) 0x200008000200) 60) 0x8000200008000) 60) 0x200008000200008) 60) 0x200008000200) 60) 0x8000000000000) 60) 0x0) 60) 0xffffe00000) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xc00000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x2000020001f0007) 60) 0xc001f0007c001f0) 60) 0x7c001f0007c00) 60) 0x1f0007c001f0007) 60) 0xc001f0007c001f0) 60) 0x7c001f0007c00) 60) 0x1f00000000ffffe) 60) 0xffffeffffeffffe) 60) 0xffffe0000000000) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdff 60) 0xff7fffdffff0000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x7) 60) 0xc0007c0007c0007) 60) 0xc0007c0007c0007) 60) 0xc0007c0007c0007) 60) 0xc0007c0007c0007) 60) 0xc0007c0007c0007) 60) 0xc0007c000200008) 60) 0x200008000200) 60) 0x8000200008000) 60) 0x200008000200008) 60) 0x200008000200) 60) 0x8000200008000) 60) 0x20000ffffe00000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff0000 60) 0x0) 60) 0x1ffff0000000) 60) 0x0) 60) 0x0) 60) 0x410004100041000) 60) 0x410004100041000) 60) 0x410004100041000) 60) 0x410004100041000) 60) 0x410004100041000) 60) 0x410004100011220) 60) 0x448811220448811) 60) 0x220448811220448) 60) 0x811220448811220) 60) 0x448811220448811) 60) 0x220448811220448) 60) 0x811220000000000) 60) 0x0) 60) 0xffffe0000000000) 60) 0xffffe00000) 60) 0xffffe00000) 60) 0xffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc00000000 60) 0x7) 60) 0xfffc00000000000) 60) 0x7fffc00000000) 60) 0x1ffff00001ffff0) 60) 0x822508225082250) 60) 0x822508225082250) 60) 0x822508225082250) 60) 0x822508225082250) 60) 0x822508225082250) 60) 0x822508225020000) 60) 0x800020000800020) 60) 0x800020000800) 60) 0x20000800020000) 60) 0x800020000800020) 60) 0x800020000800) 60) 0x20000000000000) 60) 0xffffe) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff0 60) 0x1ff) 60) 0xff0000000007fff) 60) 0xc00000000000000) 60) 0x44800448004480) 60) 0x44800448004480) 60) 0x44800448004480) 60) 0x44800448004480) 60) 0x44800448004480) 60) 0x44800448240049) 60) 0x1240049001240) 60) 0x49001240049001) 60) 0x240049001240049) 60) 0x1240049001240) 60) 0x49001240049001) 60) 0x24004ffffe00000) 60) 0xffffe00000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xffffe00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff 60) 0xff0000000000000) 60) 0x7fffc00000) 60) 0x0) 60) 0x1ffff0000) 60) 0x1) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810082082) 60) 0x82082082082082) 60) 0x82082082082082) 60) 0x82082082082082) 60) 0x82082082082082) 60) 0x82082082082082) 60) 0x82080000000000) 60) 0xffffe0000000000) 60) 0x0) 60) 0xffffe0000000000) 60) 0x0) 60) 0xffffe0000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc00 60) 0x7fff) 60) 0xc00000000000000) 60) 0x7fffc00) 60) 0x0) 60) 0x2) 60) 0x208022080220802) 60) 0x208022080220802) 60) 0x208022080220802) 60) 0x208022080220802) 60) 0x208022080220802) 60) 0x208022080008500) 60) 0x214008500214008) 60) 0x500214008500214) 60) 0x8500214008500) 60) 0x214008500214008) 60) 0x500214008500214) 60) 0x8500000000000) 60) 0x0) 60) 0xffffe00000) 60) 0x0) 60) 0xffffe00000ffffe) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff0000000 60) 0x0) 60) 0x1ffff0000000000) 60) 0x0) 60) 0x0) 60) 0x7fffc00004) 60) 0x100241002410024) 60) 0x100241002410024) 60) 0x100241002410024) 60) 0x100241002410024) 60) 0x100241002410024) 60) 0x100241002104804) 60) 0x120104804120104) 60) 0x804120104804120) 60) 0x104804120104804) 60) 0x120104804120104) 60) 0x804120104804120) 60) 0x1048000000ffffe) 60) 0x0) 60) 0xffffe) 60) 0xffffe) 60) 0x0) 60) 0x0)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
lemma rIdxAux_bound (P : List ℕ) (m s k : ℕ) : rIdxAux P m s k = 0 ∨ (k ≤ rIdxAux P m s k ∧ rIdxAux P m s k < k + P.length) := by
  induction P generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
lemma rIdxAux_inj (P : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux P m s k ≠ 0 → rIdxAux P m s k = rIdxAux P m s' k → s = s' := by
  induction P with
  | nil => intro s s' k _ h1; simp [rIdxAux] at h1
  | cons w ws ih =>
    intro s s' k hk h1 he
    unfold rIdxAux at h1 he
    cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
    · exact ih (by omega) h1 he
    · rcases rIdxAux_bound ws m s (k + 1) with h0 | ⟨hb, _⟩
      · exact absurd h0 h1
      · omega
    · rcases rIdxAux_bound ws m s' (k + 1) with h0 | ⟨hb, _⟩
      · rw [he] at h1; exact absurd h0 h1
      · omega
    · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma rIdxAux_pos (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ P, w &&& m = s) → rIdxAux P m s k ≠ 0 := by
  induction P with
  | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
  | cons w ws ih =>
    intro k hk ⟨w', hw', he⟩
    unfold rIdxAux
    cases c1 : Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false]
      refine ih (by omega) ⟨w', ?_, he⟩
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · rw [nl, he, Nat.beq_refl] at c1; simp at c1
      · exact hw'
    · simp only [Bool.cond_true]; omega
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 12 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 12 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
lemma mkW_ok (P : List ℕ) (m s : ℕ) : WOk P (mkW P m s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 181
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil =>
    intro c h hc hh r hr hcov
    obtain rfl := List.sublist_nil.1 hr
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hl : l.testBit i with
      | false =>
        cases hb : c.testBit i with
        | false => rfl
        | true => have bad := hc i hb; simp [hl] at bad
      | true =>
        rcases hcov i hl with good | bad
        · exact good
        · simp [cov] at bad
    simpa [anySub, eq] using hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P m (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_136026_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_136026_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def UNOT : ℕ := 16
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q UNOT (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < min L (UNOT + 1), ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q UNOT (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, ht1, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl ht1 hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl ht1 hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl ht1 (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ht1 ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ht1 ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 (UNOT + 1))))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range (min L (UNOT + 1))).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def ncL (gs : List Gate) : ℕ := (gs.filter fun g => isNotOp g.op).length
lemma ncL_eq (C : Circuit) : ncL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold ncL PEqualNP.NotBracket.notCount
  congr 1; apply List.filter_congr; intro g _; cases g.op <;> rfl
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (ncL gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length (ncL (g :: gs)) S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) (by unfold ncL; simp only [List.filter_cons]; split_ifs <;> simp) subset_rfl
    have go : Sol Z0 m T gs.length (ncL gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.and, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.or, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: r =>
        have : ncL ({ op := GateOp.not, inputs := i :: r } :: gs) = ncL gs + 1 := rfl
        rw [this]; exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i j : Fin 6) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i j : Fin 6) : Bool := (5087861853 : ℕ).testBit (6 * i.val + j.val)
def pairedRows : ℕ := 0x238e38e38e38e38e38e38e38e30228a28a28a28a28a28a28a28a202186186186186186186186186101f7df7df7df7df7df7df7df7df01e79e79e79e79e79e79e79e79e01c71c71c71c71c71c71c71c71c0175d75d75d75d75d75d75d75d70155555555555555555555555550145145145145145145145145140134d34d34d34d34d34d34d34d301249249249249249249249249201041041041041041041041041000e38e38e38e38e38e38e38e38e00d34d34d34d34d34d34d34d34d0092492492492492492492492490082082082082082082082082080071c71c71c71c71c71c71c71c70051451451451451451451451450010410410410410410410410410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e3492071410238a17de7175544d240e34920714100081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200081d6da6585913cc2ca1840c200082082082082082082082082082080075d75d75d75d75d75d75d75d75d7406db6db6db6db6db6db6db6db6db6c069a69a69a69a69a69a69a69a69a6806596596596596596596596596596406186186186186186186186186186005965965965965965965965965965804514514514514514514514514514403cf3cf3cf3cf3cf3cf3cf3cf3cf3c030c30c30c30c30c30c30c30c30c3002cb2cb2cb2cb2cb2cb2cb2cb2cb2c028a28a28a28a28a28a28a28a28a2801861861861861861861861861861801041041041041041041041041041000c30c30c30c30c30c30c30c30c30c0082082082082082082082082082080000000000000000000000000000000
def chosenPair (k : ℕ) : Fin 6 × Fin 6 :=
  let code := (pairedRows >>> (6 * k)) % 64
  (⟨(code / 6) % 6, Nat.mod_lt _ (by decide)⟩, ⟨code % 6, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 1366, (mz 0).testBit k.val = true →
    inputs.map (fun x => x.testBit k.val) = question (chosenPair k.val).1 (chosenPair k.val).2 ∧
      answer (chosenPair k.val).1 (chosenPair k.val).2 = (tz 0).testBit k.val := by decide +kernel

lemma onRows (D : Circuit) (fan : FanInTwo D) (hnot : PEqualNP.NotBracket.notCount D ≤ UNOT)
    (right : ∀ (i j : Fin 6), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size UNOT (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, by simpa [rawL] using hw, rfl⟩
  refine (ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩).mono le_rfl (by simpa [ncL_eq ⟨gs, out⟩] using hnot) subset_rfl
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 1366 := by
      by_contra! large
      have small : mz 0 < 2 ^ 1366 := by decide +kernel
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))
      simp [active] at off
    obtain ⟨hq, ha⟩ := rows ⟨k, within⟩ active
    rw [← getD_map, ex_bit (mz 0) active gs inputs fan, hq]
    exact (right (chosenPair k).1 (chosenPair k).2).trans ha
  · have off := Bool.eq_false_iff.mpr active
    have left := congrArg (fun n : ℕ => n.testBit k) outSub
    have rhs := congrArg (fun n : ℕ => n.testBit k) targetSub
    simp only [Nat.testBit_and, off, Bool.and_false] at left rhs
    exact left.symm.trans rhs

def refs485 : List (Nat × Nat) := []
theorem refs485ok : ∀ e∈refs485, Imp [] e.1 e.2 := by
  simp [refs485]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res485 : Imp [] 485 6 := imp_okE (e:=(485,6)) (E:=[]) (Q:=refs485) (Or.inl rfl) (by decide +kernel) refs485ok
def refs486 : List (Nat × Nat) := []
theorem refs486ok : ∀ e∈refs486, Imp [] e.1 e.2 := by
  simp [refs486]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res486 : Imp [] 486 6 := imp_okE (e:=(486,6)) (E:=[]) (Q:=refs486) (Or.inl rfl) (by decide +kernel) refs486ok
def refs492 : List (Nat × Nat) := []
theorem refs492ok : ∀ e∈refs492, Imp [] e.1 e.2 := by
  simp [refs492]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res492 : Imp [] 492 6 := imp_okE (e:=(492,6)) (E:=[]) (Q:=refs492) (Or.inl rfl) (by decide +kernel) refs492ok
def refs497 : List (Nat × Nat) := []
theorem refs497ok : ∀ e∈refs497, Imp [] e.1 e.2 := by
  simp [refs497]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res497 : Imp [] 497 6 := imp_okE (e:=(497,6)) (E:=[]) (Q:=refs497) (Or.inl rfl) (by decide +kernel) refs497ok
def refs498 : List (Nat × Nat) := []
theorem refs498ok : ∀ e∈refs498, Imp [] e.1 e.2 := by
  simp [refs498]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res498 : Imp [] 498 6 := imp_okE (e:=(498,6)) (E:=[]) (Q:=refs498) (Or.inl rfl) (by decide +kernel) refs498ok
def refs504 : List (Nat × Nat) := []
theorem refs504ok : ∀ e∈refs504, Imp [] e.1 e.2 := by
  simp [refs504]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res504 : Imp [] 504 6 := imp_okE (e:=(504,6)) (E:=[]) (Q:=refs504) (Or.inl rfl) (by decide +kernel) refs504ok
def refs711 : List (Nat × Nat) := []
theorem refs711ok : ∀ e∈refs711, Imp [] e.1 e.2 := by
  simp [refs711]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res711 : Imp [] 711 6 := imp_okE (e:=(711,6)) (E:=[]) (Q:=refs711) (Or.inl rfl) (by decide +kernel) refs711ok
def refs717 : List (Nat × Nat) := []
theorem refs717ok : ∀ e∈refs717, Imp [] e.1 e.2 := by
  simp [refs717]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res717 : Imp [] 717 6 := imp_okE (e:=(717,6)) (E:=[]) (Q:=refs717) (Or.inl rfl) (by decide +kernel) refs717ok
def refs725 : List (Nat × Nat) := []
theorem refs725ok : ∀ e∈refs725, Imp [] e.1 e.2 := by
  simp [refs725]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res725 : Imp [] 725 6 := imp_okE (e:=(725,6)) (E:=[]) (Q:=refs725) (Or.inl rfl) (by decide +kernel) refs725ok
def refs729 : List (Nat × Nat) := []
theorem refs729ok : ∀ e∈refs729, Imp [] e.1 e.2 := by
  simp [refs729]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res729 : Imp [] 729 6 := imp_okE (e:=(729,6)) (E:=[]) (Q:=refs729) (Or.inl rfl) (by decide +kernel) refs729ok
def refs730 : List (Nat × Nat) := []
theorem refs730ok : ∀ e∈refs730, Imp [] e.1 e.2 := by
  simp [refs730]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res730 : Imp [] 730 6 := imp_okE (e:=(730,6)) (E:=[]) (Q:=refs730) (Or.inl rfl) (by decide +kernel) refs730ok
def refs732 : List (Nat × Nat) := []
theorem refs732ok : ∀ e∈refs732, Imp [] e.1 e.2 := by
  simp [refs732]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res732 : Imp [] 732 6 := imp_okE (e:=(732,6)) (E:=[]) (Q:=refs732) (Or.inl rfl) (by decide +kernel) refs732ok
def refs739 : List (Nat × Nat) := []
theorem refs739ok : ∀ e∈refs739, Imp [] e.1 e.2 := by
  simp [refs739]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res739 : Imp [] 739 6 := imp_okE (e:=(739,6)) (E:=[]) (Q:=refs739) (Or.inl rfl) (by decide +kernel) refs739ok
def refs741 : List (Nat × Nat) := []
theorem refs741ok : ∀ e∈refs741, Imp [] e.1 e.2 := by
  simp [refs741]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res741 : Imp [] 741 6 := imp_okE (e:=(741,6)) (E:=[]) (Q:=refs741) (Or.inl rfl) (by decide +kernel) refs741ok
def refs742 : List (Nat × Nat) := []
theorem refs742ok : ∀ e∈refs742, Imp [] e.1 e.2 := by
  simp [refs742]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res742 : Imp [] 742 6 := imp_okE (e:=(742,6)) (E:=[]) (Q:=refs742) (Or.inl rfl) (by decide +kernel) refs742ok
def refs746 : List (Nat × Nat) := []
theorem refs746ok : ∀ e∈refs746, Imp [] e.1 e.2 := by
  simp [refs746]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res746 : Imp [] 746 6 := imp_okE (e:=(746,6)) (E:=[]) (Q:=refs746) (Or.inl rfl) (by decide +kernel) refs746ok
def refs748 : List (Nat × Nat) := []
theorem refs748ok : ∀ e∈refs748, Imp [] e.1 e.2 := by
  simp [refs748]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res748 : Imp [] 748 6 := imp_okE (e:=(748,6)) (E:=[]) (Q:=refs748) (Or.inl rfl) (by decide +kernel) refs748ok
def refs754 : List (Nat × Nat) := []
theorem refs754ok : ∀ e∈refs754, Imp [] e.1 e.2 := by
  simp [refs754]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res754 : Imp [] 754 6 := imp_okE (e:=(754,6)) (E:=[]) (Q:=refs754) (Or.inl rfl) (by decide +kernel) refs754ok
def refs760 : List (Nat × Nat) := []
theorem refs760ok : ∀ e∈refs760, Imp [] e.1 e.2 := by
  simp [refs760]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res760 : Imp [] 760 6 := imp_okE (e:=(760,6)) (E:=[]) (Q:=refs760) (Or.inl rfl) (by decide +kernel) refs760ok
def refs867 : List (Nat × Nat) := []
theorem refs867ok : ∀ e∈refs867, Imp [] e.1 e.2 := by
  simp [refs867]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res867 : Imp [] 867 6 := imp_okE (e:=(867,6)) (E:=[]) (Q:=refs867) (Or.inl rfl) (by decide +kernel) refs867ok
def refs869 : List (Nat × Nat) := []
theorem refs869ok : ∀ e∈refs869, Imp [] e.1 e.2 := by
  simp [refs869]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res869 : Imp [] 869 6 := imp_okE (e:=(869,6)) (E:=[]) (Q:=refs869) (Or.inl rfl) (by decide +kernel) refs869ok
def refs874 : List (Nat × Nat) := []
theorem refs874ok : ∀ e∈refs874, Imp [] e.1 e.2 := by
  simp [refs874]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res874 : Imp [] 874 6 := imp_okE (e:=(874,6)) (E:=[]) (Q:=refs874) (Or.inl rfl) (by decide +kernel) refs874ok
def refs876 : List (Nat × Nat) := []
theorem refs876ok : ∀ e∈refs876, Imp [] e.1 e.2 := by
  simp [refs876]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res876 : Imp [] 876 6 := imp_okE (e:=(876,6)) (E:=[]) (Q:=refs876) (Or.inl rfl) (by decide +kernel) refs876ok
def refs934 : List (Nat × Nat) := []
theorem refs934ok : ∀ e∈refs934, Imp [] e.1 e.2 := by
  simp [refs934]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res934 : Imp [] 934 6 := imp_okE (e:=(934,6)) (E:=[]) (Q:=refs934) (Or.inl rfl) (by decide +kernel) refs934ok
def refs946 : List (Nat × Nat) := []
theorem refs946ok : ∀ e∈refs946, Imp [] e.1 e.2 := by
  simp [refs946]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res946 : Imp [] 946 6 := imp_okE (e:=(946,6)) (E:=[]) (Q:=refs946) (Or.inl rfl) (by decide +kernel) refs946ok
def refs1241 : List (Nat × Nat) := []
theorem refs1241ok : ∀ e∈refs1241, Imp [] e.1 e.2 := by
  simp [refs1241]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1241 : Imp [] 1241 6 := imp_okE (e:=(1241,6)) (E:=[]) (Q:=refs1241) (Or.inl rfl) (by decide +kernel) refs1241ok
def refs1242 : List (Nat × Nat) := []
theorem refs1242ok : ∀ e∈refs1242, Imp [] e.1 e.2 := by
  simp [refs1242]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1242 : Imp [] 1242 6 := imp_okE (e:=(1242,6)) (E:=[]) (Q:=refs1242) (Or.inl rfl) (by decide +kernel) refs1242ok
def refs1244 : List (Nat × Nat) := []
theorem refs1244ok : ∀ e∈refs1244, Imp [] e.1 e.2 := by
  simp [refs1244]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1244 : Imp [] 1244 6 := imp_okE (e:=(1244,6)) (E:=[]) (Q:=refs1244) (Or.inl rfl) (by decide +kernel) refs1244ok
def refs1272 : List (Nat × Nat) := []
theorem refs1272ok : ∀ e∈refs1272, Imp [] e.1 e.2 := by
  simp [refs1272]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1272 : Imp [] 1272 6 := imp_okE (e:=(1272,6)) (E:=[]) (Q:=refs1272) (Or.inl rfl) (by decide +kernel) refs1272ok
def refs1690 : List (Nat × Nat) := []
theorem refs1690ok : ∀ e∈refs1690, Imp [] e.1 e.2 := by
  simp [refs1690]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1690 : Imp [] 1690 6 := imp_okE (e:=(1690,6)) (E:=[]) (Q:=refs1690) (Or.inl rfl) (by decide +kernel) refs1690ok
def refs1692 : List (Nat × Nat) := []
theorem refs1692ok : ∀ e∈refs1692, Imp [] e.1 e.2 := by
  simp [refs1692]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1692 : Imp [] 1692 6 := imp_okE (e:=(1692,6)) (E:=[]) (Q:=refs1692) (Or.inl rfl) (by decide +kernel) refs1692ok
def refs2253 : List (Nat × Nat) := []
theorem refs2253ok : ∀ e∈refs2253, Imp [] e.1 e.2 := by
  simp [refs2253]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2253 : Imp [] 2253 6 := imp_okE (e:=(2253,6)) (E:=[]) (Q:=refs2253) (Or.inl rfl) (by decide +kernel) refs2253ok
def refs2281 : List (Nat × Nat) := []
theorem refs2281ok : ∀ e∈refs2281, Imp [] e.1 e.2 := by
  simp [refs2281]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2281 : Imp [] 2281 6 := imp_okE (e:=(2281,6)) (E:=[]) (Q:=refs2281) (Or.inl rfl) (by decide +kernel) refs2281ok
def refs2403 : List (Nat × Nat) := []
theorem refs2403ok : ∀ e∈refs2403, Imp [] e.1 e.2 := by
  simp [refs2403]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2403 : Imp [] 2403 6 := imp_okE (e:=(2403,6)) (E:=[]) (Q:=refs2403) (Or.inl rfl) (by decide +kernel) refs2403ok
def refs2406 : List (Nat × Nat) := []
theorem refs2406ok : ∀ e∈refs2406, Imp [] e.1 e.2 := by
  simp [refs2406]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2406 : Imp [] 2406 6 := imp_okE (e:=(2406,6)) (E:=[]) (Q:=refs2406) (Or.inl rfl) (by decide +kernel) refs2406ok
def refs2409 : List (Nat × Nat) := []
theorem refs2409ok : ∀ e∈refs2409, Imp [] e.1 e.2 := by
  simp [refs2409]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2409 : Imp [] 2409 6 := imp_okE (e:=(2409,6)) (E:=[]) (Q:=refs2409) (Or.inl rfl) (by decide +kernel) refs2409ok
def refs2412 : List (Nat × Nat) := []
theorem refs2412ok : ∀ e∈refs2412, Imp [] e.1 e.2 := by
  simp [refs2412]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2412 : Imp [] 2412 6 := imp_okE (e:=(2412,6)) (E:=[]) (Q:=refs2412) (Or.inl rfl) (by decide +kernel) refs2412ok
def refs2469 : List (Nat × Nat) := []
theorem refs2469ok : ∀ e∈refs2469, Imp [] e.1 e.2 := by
  simp [refs2469]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2469 : Imp [] 2469 6 := imp_okE (e:=(2469,6)) (E:=[]) (Q:=refs2469) (Or.inl rfl) (by decide +kernel) refs2469ok
def refs2481 : List (Nat × Nat) := []
theorem refs2481ok : ∀ e∈refs2481, Imp [] e.1 e.2 := by
  simp [refs2481]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2481 : Imp [] 2481 6 := imp_okE (e:=(2481,6)) (E:=[]) (Q:=refs2481) (Or.inl rfl) (by decide +kernel) refs2481ok
def refs2637 : List (Nat × Nat) := []
theorem refs2637ok : ∀ e∈refs2637, Imp [] e.1 e.2 := by
  simp [refs2637]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2637 : Imp [] 2637 6 := imp_okE (e:=(2637,6)) (E:=[]) (Q:=refs2637) (Or.inl rfl) (by decide +kernel) refs2637ok
def refs2668 : List (Nat × Nat) := []
theorem refs2668ok : ∀ e∈refs2668, Imp [] e.1 e.2 := by
  simp [refs2668]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2668 : Imp [] 2668 6 := imp_okE (e:=(2668,6)) (E:=[]) (Q:=refs2668) (Or.inl rfl) (by decide +kernel) refs2668ok
def refs2695 : List (Nat × Nat) := []
theorem refs2695ok : ∀ e∈refs2695, Imp [] e.1 e.2 := by
  simp [refs2695]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2695 : Imp [] 2695 6 := imp_okE (e:=(2695,6)) (E:=[]) (Q:=refs2695) (Or.inl rfl) (by decide +kernel) refs2695ok
def refs2701 : List (Nat × Nat) := []
theorem refs2701ok : ∀ e∈refs2701, Imp [] e.1 e.2 := by
  simp [refs2701]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2701 : Imp [] 2701 6 := imp_okE (e:=(2701,6)) (E:=[]) (Q:=refs2701) (Or.inl rfl) (by decide +kernel) refs2701ok
def refs2709 : List (Nat × Nat) := []
theorem refs2709ok : ∀ e∈refs2709, Imp [] e.1 e.2 := by
  simp [refs2709]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2709 : Imp [] 2709 6 := imp_okE (e:=(2709,6)) (E:=[]) (Q:=refs2709) (Or.inl rfl) (by decide +kernel) refs2709ok
def refs2713 : List (Nat × Nat) := []
theorem refs2713ok : ∀ e∈refs2713, Imp [] e.1 e.2 := by
  simp [refs2713]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2713 : Imp [] 2713 6 := imp_okE (e:=(2713,6)) (E:=[]) (Q:=refs2713) (Or.inl rfl) (by decide +kernel) refs2713ok
def refs2723 : List (Nat × Nat) := []
theorem refs2723ok : ∀ e∈refs2723, Imp [] e.1 e.2 := by
  simp [refs2723]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2723 : Imp [] 2723 6 := imp_okE (e:=(2723,6)) (E:=[]) (Q:=refs2723) (Or.inl rfl) (by decide +kernel) refs2723ok
def refs2725 : List (Nat × Nat) := []
theorem refs2725ok : ∀ e∈refs2725, Imp [] e.1 e.2 := by
  simp [refs2725]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2725 : Imp [] 2725 6 := imp_okE (e:=(2725,6)) (E:=[]) (Q:=refs2725) (Or.inl rfl) (by decide +kernel) refs2725ok
def refs2851 : List (Nat × Nat) := []
theorem refs2851ok : ∀ e∈refs2851, Imp [] e.1 e.2 := by
  simp [refs2851]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2851 : Imp [] 2851 6 := imp_okE (e:=(2851,6)) (E:=[]) (Q:=refs2851) (Or.inl rfl) (by decide +kernel) refs2851ok
def refs2853 : List (Nat × Nat) := []
theorem refs2853ok : ∀ e∈refs2853, Imp [] e.1 e.2 := by
  simp [refs2853]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2853 : Imp [] 2853 6 := imp_okE (e:=(2853,6)) (E:=[]) (Q:=refs2853) (Or.inl rfl) (by decide +kernel) refs2853ok
def refs2854 : List (Nat × Nat) := []
theorem refs2854ok : ∀ e∈refs2854, Imp [] e.1 e.2 := by
  simp [refs2854]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2854 : Imp [] 2854 6 := imp_okE (e:=(2854,6)) (E:=[]) (Q:=refs2854) (Or.inl rfl) (by decide +kernel) refs2854ok
def refs3225 : List (Nat × Nat) := []
theorem refs3225ok : ∀ e∈refs3225, Imp [] e.1 e.2 := by
  simp [refs3225]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3225 : Imp [] 3225 6 := imp_okE (e:=(3225,6)) (E:=[]) (Q:=refs3225) (Or.inl rfl) (by decide +kernel) refs3225ok
def refs203 : List (Nat × Nat) := []
theorem refs203ok : ∀ e∈refs203, Imp [] e.1 e.2 := by
  simp [refs203]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res203 : Imp [] 203 6 := imp_okE (e:=(203,6)) (E:=[]) (Q:=refs203) (Or.inl rfl) (by decide +kernel) refs203ok
def refs457 : List (Nat × Nat) := []
theorem refs457ok : ∀ e∈refs457, Imp [] e.1 e.2 := by
  simp [refs457]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res457 : Imp [] 457 6 := imp_okE (e:=(457,6)) (E:=[]) (Q:=refs457) (Or.inl rfl) (by decide +kernel) refs457ok
def refs458 : List (Nat × Nat) := []
theorem refs458ok : ∀ e∈refs458, Imp [] e.1 e.2 := by
  simp [refs458]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res458 : Imp [] 458 6 := imp_okE (e:=(458,6)) (E:=[]) (Q:=refs458) (Or.inl rfl) (by decide +kernel) refs458ok
def refs468 : List (Nat × Nat) := []
theorem refs468ok : ∀ e∈refs468, Imp [] e.1 e.2 := by
  simp [refs468]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res468 : Imp [] 468 6 := imp_okE (e:=(468,6)) (E:=[]) (Q:=refs468) (Or.inl rfl) (by decide +kernel) refs468ok
def refs651 : List (Nat × Nat) := []
theorem refs651ok : ∀ e∈refs651, Imp [] e.1 e.2 := by
  simp [refs651]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res651 : Imp [] 651 6 := imp_okE (e:=(651,6)) (E:=[]) (Q:=refs651) (Or.inl rfl) (by decide +kernel) refs651ok
def refs654 : List (Nat × Nat) := []
theorem refs654ok : ∀ e∈refs654, Imp [] e.1 e.2 := by
  simp [refs654]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res654 : Imp [] 654 6 := imp_okE (e:=(654,6)) (E:=[]) (Q:=refs654) (Or.inl rfl) (by decide +kernel) refs654ok
def refs662 : List (Nat × Nat) := []
theorem refs662ok : ∀ e∈refs662, Imp [] e.1 e.2 := by
  simp [refs662]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res662 : Imp [] 662 6 := imp_okE (e:=(662,6)) (E:=[]) (Q:=refs662) (Or.inl rfl) (by decide +kernel) refs662ok
def refs689 : List (Nat × Nat) := []
theorem refs689ok : ∀ e∈refs689, Imp [] e.1 e.2 := by
  simp [refs689]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res689 : Imp [] 689 6 := imp_okE (e:=(689,6)) (E:=[]) (Q:=refs689) (Or.inl rfl) (by decide +kernel) refs689ok
def refs817 : List (Nat × Nat) := []
theorem refs817ok : ∀ e∈refs817, Imp [] e.1 e.2 := by
  simp [refs817]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res817 : Imp [] 817 6 := imp_okE (e:=(817,6)) (E:=[]) (Q:=refs817) (Or.inl rfl) (by decide +kernel) refs817ok
def refs841 : List (Nat × Nat) := []
theorem refs841ok : ∀ e∈refs841, Imp [] e.1 e.2 := by
  simp [refs841]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res841 : Imp [] 841 6 := imp_okE (e:=(841,6)) (E:=[]) (Q:=refs841) (Or.inl rfl) (by decide +kernel) refs841ok
def refs906 : List (Nat × Nat) := []
theorem refs906ok : ∀ e∈refs906, Imp [] e.1 e.2 := by
  simp [refs906]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res906 : Imp [] 906 6 := imp_okE (e:=(906,6)) (E:=[]) (Q:=refs906) (Or.inl rfl) (by decide +kernel) refs906ok
def refs992 : List (Nat × Nat) := []
theorem refs992ok : ∀ e∈refs992, Imp [] e.1 e.2 := by
  simp [refs992]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res992 : Imp [] 992 6 := imp_okE (e:=(992,6)) (E:=[]) (Q:=refs992) (Or.inl rfl) (by decide +kernel) refs992ok
def refs1384 : List (Nat × Nat) := []
theorem refs1384ok : ∀ e∈refs1384, Imp [] e.1 e.2 := by
  simp [refs1384]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1384 : Imp [] 1384 6 := imp_okE (e:=(1384,6)) (E:=[]) (Q:=refs1384) (Or.inl rfl) (by decide +kernel) refs1384ok
def refs1712 : List (Nat × Nat) := []
theorem refs1712ok : ∀ e∈refs1712, Imp [] e.1 e.2 := by
  simp [refs1712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1712 : Imp [] 1712 6 := imp_okE (e:=(1712,6)) (E:=[]) (Q:=refs1712) (Or.inl rfl) (by decide +kernel) refs1712ok
def refs1736 : List (Nat × Nat) := []
theorem refs1736ok : ∀ e∈refs1736, Imp [] e.1 e.2 := by
  simp [refs1736]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1736 : Imp [] 1736 6 := imp_okE (e:=(1736,6)) (E:=[]) (Q:=refs1736) (Or.inl rfl) (by decide +kernel) refs1736ok
def refs2123 : List (Nat × Nat) := []
theorem refs2123ok : ∀ e∈refs2123, Imp [] e.1 e.2 := by
  simp [refs2123]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2123 : Imp [] 2123 6 := imp_okE (e:=(2123,6)) (E:=[]) (Q:=refs2123) (Or.inl rfl) (by decide +kernel) refs2123ok
def refs2126 : List (Nat × Nat) := []
theorem refs2126ok : ∀ e∈refs2126, Imp [] e.1 e.2 := by
  simp [refs2126]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2126 : Imp [] 2126 6 := imp_okE (e:=(2126,6)) (E:=[]) (Q:=refs2126) (Or.inl rfl) (by decide +kernel) refs2126ok
def refs2138 : List (Nat × Nat) := []
theorem refs2138ok : ∀ e∈refs2138, Imp [] e.1 e.2 := by
  simp [refs2138]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2138 : Imp [] 2138 6 := imp_okE (e:=(2138,6)) (E:=[]) (Q:=refs2138) (Or.inl rfl) (by decide +kernel) refs2138ok
def refs2140 : List (Nat × Nat) := []
theorem refs2140ok : ∀ e∈refs2140, Imp [] e.1 e.2 := by
  simp [refs2140]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2140 : Imp [] 2140 6 := imp_okE (e:=(2140,6)) (E:=[]) (Q:=refs2140) (Or.inl rfl) (by decide +kernel) refs2140ok
def refs2154 : List (Nat × Nat) := []
theorem refs2154ok : ∀ e∈refs2154, Imp [] e.1 e.2 := by
  simp [refs2154]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2154 : Imp [] 2154 6 := imp_okE (e:=(2154,6)) (E:=[]) (Q:=refs2154) (Or.inl rfl) (by decide +kernel) refs2154ok
def refs2168 : List (Nat × Nat) := []
theorem refs2168ok : ∀ e∈refs2168, Imp [] e.1 e.2 := by
  simp [refs2168]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2168 : Imp [] 2168 6 := imp_okE (e:=(2168,6)) (E:=[]) (Q:=refs2168) (Or.inl rfl) (by decide +kernel) refs2168ok
def refs2250 : List (Nat × Nat) := []
theorem refs2250ok : ∀ e∈refs2250, Imp [] e.1 e.2 := by
  simp [refs2250]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2250 : Imp [] 2250 6 := imp_okE (e:=(2250,6)) (E:=[]) (Q:=refs2250) (Or.inl rfl) (by decide +kernel) refs2250ok
def refs2264 : List (Nat × Nat) := []
theorem refs2264ok : ∀ e∈refs2264, Imp [] e.1 e.2 := by
  simp [refs2264]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2264 : Imp [] 2264 6 := imp_okE (e:=(2264,6)) (E:=[]) (Q:=refs2264) (Or.inl rfl) (by decide +kernel) refs2264ok
def refs2354 : List (Nat × Nat) := []
theorem refs2354ok : ∀ e∈refs2354, Imp [] e.1 e.2 := by
  simp [refs2354]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2354 : Imp [] 2354 6 := imp_okE (e:=(2354,6)) (E:=[]) (Q:=refs2354) (Or.inl rfl) (by decide +kernel) refs2354ok
def refs2378 : List (Nat × Nat) := []
theorem refs2378ok : ∀ e∈refs2378, Imp [] e.1 e.2 := by
  simp [refs2378]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2378 : Imp [] 2378 6 := imp_okE (e:=(2378,6)) (E:=[]) (Q:=refs2378) (Or.inl rfl) (by decide +kernel) refs2378ok
def refs2528 : List (Nat × Nat) := []
theorem refs2528ok : ∀ e∈refs2528, Imp [] e.1 e.2 := by
  simp [refs2528]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2528 : Imp [] 2528 6 := imp_okE (e:=(2528,6)) (E:=[]) (Q:=refs2528) (Or.inl rfl) (by decide +kernel) refs2528ok
def refs2634 : List (Nat × Nat) := []
theorem refs2634ok : ∀ e∈refs2634, Imp [] e.1 e.2 := by
  simp [refs2634]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2634 : Imp [] 2634 6 := imp_okE (e:=(2634,6)) (E:=[]) (Q:=refs2634) (Or.inl rfl) (by decide +kernel) refs2634ok
def refs2698 : List (Nat × Nat) := []
theorem refs2698ok : ∀ e∈refs2698, Imp [] e.1 e.2 := by
  simp [refs2698]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2698 : Imp [] 2698 6 := imp_okE (e:=(2698,6)) (E:=[]) (Q:=refs2698) (Or.inl rfl) (by decide +kernel) refs2698ok
def refs2706 : List (Nat × Nat) := []
theorem refs2706ok : ∀ e∈refs2706, Imp [] e.1 e.2 := by
  simp [refs2706]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2706 : Imp [] 2706 6 := imp_okE (e:=(2706,6)) (E:=[]) (Q:=refs2706) (Or.inl rfl) (by decide +kernel) refs2706ok
def refs2736 : List (Nat × Nat) := []
theorem refs2736ok : ∀ e∈refs2736, Imp [] e.1 e.2 := by
  simp [refs2736]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2736 : Imp [] 2736 6 := imp_okE (e:=(2736,6)) (E:=[]) (Q:=refs2736) (Or.inl rfl) (by decide +kernel) refs2736ok
def refs3146 : List (Nat × Nat) := []
theorem refs3146ok : ∀ e∈refs3146, Imp [] e.1 e.2 := by
  simp [refs3146]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3146 : Imp [] 3146 6 := imp_okE (e:=(3146,6)) (E:=[]) (Q:=refs3146) (Or.inl rfl) (by decide +kernel) refs3146ok
def refs205 : List (Nat × Nat) := [(717, 6), (2253, 6)]
theorem refs205ok : ∀ e∈refs205, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs205,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res717
  · exact res2253
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res205 : Imp [] 205 7 := imp_okE (e:=(205,7)) (E:=[]) (Q:=refs205) (Or.inl rfl) (by decide +kernel) refs205ok
def refs217 : List (Nat × Nat) := [(729, 6), (1241, 6)]
theorem refs217ok : ∀ e∈refs217, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs217,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res729
  · exact res1241
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res217 : Imp [] 217 7 := imp_okE (e:=(217,7)) (E:=[]) (Q:=refs217) (Or.inl rfl) (by decide +kernel) refs217ok
def refs218 : List (Nat × Nat) := [(730, 6), (1242, 6)]
theorem refs218ok : ∀ e∈refs218, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs218,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res730
  · exact res1242
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res218 : Imp [] 218 7 := imp_okE (e:=(218,7)) (E:=[]) (Q:=refs218) (Or.inl rfl) (by decide +kernel) refs218ok
def refs220 : List (Nat × Nat) := [(732, 6), (1244, 6)]
theorem refs220ok : ∀ e∈refs220, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs220,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res732
  · exact res1244
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res220 : Imp [] 220 7 := imp_okE (e:=(220,7)) (E:=[]) (Q:=refs220) (Or.inl rfl) (by decide +kernel) refs220ok
def refs233 : List (Nat × Nat) := [(2281, 6)]
theorem refs233ok : ∀ e∈refs233, Imp [] e.1 e.2 := one1 res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res233 : Imp [] 233 7 := imp_okE (e:=(233,7)) (E:=[]) (Q:=refs233) (Or.inl rfl) (by decide +kernel) refs233ok
def refs234 : List (Nat × Nat) := [(746, 6)]
theorem refs234ok : ∀ e∈refs234, Imp [] e.1 e.2 := one1 res746
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res234 : Imp [] 234 7 := imp_okE (e:=(234,7)) (E:=[]) (Q:=refs234) (Or.inl rfl) (by decide +kernel) refs234ok
def refs241 : List (Nat × Nat) := [(497, 6)]
theorem refs241ok : ∀ e∈refs241, Imp [] e.1 e.2 := one1 res497
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res241 : Imp [] 241 7 := imp_okE (e:=(241,7)) (E:=[]) (Q:=refs241) (Or.inl rfl) (by decide +kernel) refs241ok
def refs242 : List (Nat × Nat) := [(498, 6), (754, 6)]
theorem refs242ok : ∀ e∈refs242, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs242,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res498
  · exact res754
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res242 : Imp [] 242 7 := imp_okE (e:=(242,7)) (E:=[]) (Q:=refs242) (Or.inl rfl) (by decide +kernel) refs242ok
def refs248 : List (Nat × Nat) := [(504, 6), (760, 6), (1272, 6)]
theorem refs248ok : ∀ e∈refs248, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs248,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res504
  · exact res760
  · exact res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res248 : Imp [] 248 7 := imp_okE (e:=(248,7)) (E:=[]) (Q:=refs248) (Or.inl rfl) (by decide +kernel) refs248ok
def refs361 : List (Nat × Nat) := [(2409, 6)]
theorem refs361ok : ∀ e∈refs361, Imp [] e.1 e.2 := one1 res2409
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res361 : Imp [] 361 7 := imp_okE (e:=(361,7)) (E:=[]) (Q:=refs361) (Or.inl rfl) (by decide +kernel) refs361ok
def refs362 : List (Nat × Nat) := [(874, 6)]
theorem refs362ok : ∀ e∈refs362, Imp [] e.1 e.2 := one1 res874
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res362 : Imp [] 362 7 := imp_okE (e:=(362,7)) (E:=[]) (Q:=refs362) (Or.inl rfl) (by decide +kernel) refs362ok
def refs364 : List (Nat × Nat) := [(492, 6), (876, 6), (2412, 6)]
theorem refs364ok : ∀ e∈refs364, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs364,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res492
  · exact res876
  · exact res2412
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res364 : Imp [] 364 7 := imp_okE (e:=(364,7)) (E:=[]) (Q:=refs364) (Or.inl rfl) (by decide +kernel) refs364ok
def refs369 : List (Nat × Nat) := [(497, 6)]
theorem refs369ok : ∀ e∈refs369, Imp [] e.1 e.2 := one1 res497
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res369 : Imp [] 369 7 := imp_okE (e:=(369,7)) (E:=[]) (Q:=refs369) (Or.inl rfl) (by decide +kernel) refs369ok
def refs370 : List (Nat × Nat) := [(498, 6)]
theorem refs370ok : ∀ e∈refs370, Imp [] e.1 e.2 := one1 res498
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res370 : Imp [] 370 7 := imp_okE (e:=(370,7)) (E:=[]) (Q:=refs370) (Or.inl rfl) (by decide +kernel) refs370ok
def refs376 : List (Nat × Nat) := [(504, 6)]
theorem refs376ok : ∀ e∈refs376, Imp [] e.1 e.2 := one1 res504
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res376 : Imp [] 376 7 := imp_okE (e:=(376,7)) (E:=[]) (Q:=refs376) (Or.inl rfl) (by decide +kernel) refs376ok
def refs460 : List (Nat × Nat) := [(492, 6)]
theorem refs460ok : ∀ e∈refs460, Imp [] e.1 e.2 := one1 res492
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res460 : Imp [] 460 7 := imp_okE (e:=(460,7)) (E:=[]) (Q:=refs460) (Or.inl rfl) (by decide +kernel) refs460ok
def refs465 : List (Nat × Nat) := [(497, 6)]
theorem refs465ok : ∀ e∈refs465, Imp [] e.1 e.2 := one1 res497
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res465 : Imp [] 465 7 := imp_okE (e:=(465,7)) (E:=[]) (Q:=refs465) (Or.inl rfl) (by decide +kernel) refs465ok
def refs466 : List (Nat × Nat) := [(498, 6)]
theorem refs466ok : ∀ e∈refs466, Imp [] e.1 e.2 := one1 res498
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res466 : Imp [] 466 7 := imp_okE (e:=(466,7)) (E:=[]) (Q:=refs466) (Or.inl rfl) (by decide +kernel) refs466ok
def refs472 : List (Nat × Nat) := [(504, 6)]
theorem refs472ok : ∀ e∈refs472, Imp [] e.1 e.2 := one1 res504
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res472 : Imp [] 472 7 := imp_okE (e:=(472,7)) (E:=[]) (Q:=refs472) (Or.inl rfl) (by decide +kernel) refs472ok
def refs481 : List (Nat × Nat) := [(485, 6), (497, 6)]
theorem refs481ok : ∀ e∈refs481, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs481,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res485
  · exact res497
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res481 : Imp [] 481 7 := imp_okE (e:=(481,7)) (E:=[]) (Q:=refs481) (Or.inl rfl) (by decide +kernel) refs481ok
def refs482 : List (Nat × Nat) := [(486, 6), (498, 6)]
theorem refs482ok : ∀ e∈refs482, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs482,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res486
  · exact res498
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res482 : Imp [] 482 7 := imp_okE (e:=(482,7)) (E:=[]) (Q:=refs482) (Or.inl rfl) (by decide +kernel) refs482ok
def refs484 : List (Nat × Nat) := [(485, 6), (486, 6), (492, 6)]
theorem refs484ok : ∀ e∈refs484, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs484,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res485
  · exact res486
  · exact res492
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res484 : Imp [] 484 7 := imp_okE (e:=(484,7)) (E:=[]) (Q:=refs484) (Or.inl rfl) (by decide +kernel) refs484ok
def refs496 : List (Nat × Nat) := [(497, 6), (498, 6), (504, 6)]
theorem refs496ok : ∀ e∈refs496, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs496,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res497
  · exact res498
  · exact res504
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res496 : Imp [] 496 7 := imp_okE (e:=(496,7)) (E:=[]) (Q:=refs496) (Or.inl rfl) (by decide +kernel) refs496ok
def refs589 : List (Nat × Nat) := [(717, 6), (2637, 6)]
theorem refs589ok : ∀ e∈refs589, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs589,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res717
  · exact res2637
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res589 : Imp [] 589 7 := imp_okE (e:=(589,7)) (E:=[]) (Q:=refs589) (Or.inl rfl) (by decide +kernel) refs589ok
def refs604 : List (Nat × Nat) := [(732, 6)]
theorem refs604ok : ∀ e∈refs604, Imp [] e.1 e.2 := one1 res732
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res604 : Imp [] 604 7 := imp_okE (e:=(604,7)) (E:=[]) (Q:=refs604) (Or.inl rfl) (by decide +kernel) refs604ok
def refs618 : List (Nat × Nat) := [(746, 6), (874, 6)]
theorem refs618ok : ∀ e∈refs618, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs618,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res746
  · exact res874
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res618 : Imp [] 618 7 := imp_okE (e:=(618,7)) (E:=[]) (Q:=refs618) (Or.inl rfl) (by decide +kernel) refs618ok
def refs620 : List (Nat × Nat) := [(748, 6), (876, 6), (2668, 6)]
theorem refs620ok : ∀ e∈refs620, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs620,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res748
  · exact res876
  · exact res2668
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res620 : Imp [] 620 7 := imp_okE (e:=(620,7)) (E:=[]) (Q:=refs620) (Or.inl rfl) (by decide +kernel) refs620ok
def refs632 : List (Nat × Nat) := [(760, 6)]
theorem refs632ok : ∀ e∈refs632, Imp [] e.1 e.2 := one1 res760
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res632 : Imp [] 632 7 := imp_okE (e:=(632,7)) (E:=[]) (Q:=refs632) (Or.inl rfl) (by decide +kernel) refs632ok
def refs666 : List (Nat × Nat) := [(730, 6), (1690, 6)]
theorem refs666ok : ∀ e∈refs666, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs666,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res730
  · exact res1690
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res666 : Imp [] 666 7 := imp_okE (e:=(666,7)) (E:=[]) (Q:=refs666) (Or.inl rfl) (by decide +kernel) refs666ok
def refs682 : List (Nat × Nat) := [(746, 6)]
theorem refs682ok : ∀ e∈refs682, Imp [] e.1 e.2 := one1 res746
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res682 : Imp [] 682 7 := imp_okE (e:=(682,7)) (E:=[]) (Q:=refs682) (Or.inl rfl) (by decide +kernel) refs682ok
def refs690 : List (Nat × Nat) := [(754, 6), (946, 6)]
theorem refs690ok : ∀ e∈refs690, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs690,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res754
  · exact res946
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res690 : Imp [] 690 7 := imp_okE (e:=(690,7)) (E:=[]) (Q:=refs690) (Or.inl rfl) (by decide +kernel) refs690ok
def refs696 : List (Nat × Nat) := [(760, 6)]
theorem refs696ok : ∀ e∈refs696, Imp [] e.1 e.2 := one1 res760
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res696 : Imp [] 696 7 := imp_okE (e:=(696,7)) (E:=[]) (Q:=refs696) (Or.inl rfl) (by decide +kernel) refs696ok
def refs707 : List (Nat × Nat) := [(711, 6), (739, 6)]
theorem refs707ok : ∀ e∈refs707, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs707,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res711
  · exact res739
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res707 : Imp [] 707 7 := imp_okE (e:=(707,7)) (E:=[]) (Q:=refs707) (Or.inl rfl) (by decide +kernel) refs707ok
def refs710 : List (Nat × Nat) := [(711, 6), (742, 6)]
theorem refs710ok : ∀ e∈refs710, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs710,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res711
  · exact res742
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res710 : Imp [] 710 7 := imp_okE (e:=(710,7)) (E:=[]) (Q:=refs710) (Or.inl rfl) (by decide +kernel) refs710ok
def refs713 : List (Nat × Nat) := [(717, 6), (729, 6)]
theorem refs713ok : ∀ e∈refs713, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs713,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res717
  · exact res729
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res713 : Imp [] 713 7 := imp_okE (e:=(713,7)) (E:=[]) (Q:=refs713) (Or.inl rfl) (by decide +kernel) refs713ok
def refs714 : List (Nat × Nat) := [(730, 6), (746, 6)]
theorem refs714ok : ∀ e∈refs714, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs714,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res730
  · exact res746
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res714 : Imp [] 714 7 := imp_okE (e:=(714,7)) (E:=[]) (Q:=refs714) (Or.inl rfl) (by decide +kernel) refs714ok
def refs716 : List (Nat × Nat) := [(717, 6), (732, 6), (748, 6)]
theorem refs716ok : ∀ e∈refs716, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs716,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res717
  · exact res732
  · exact res748
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res716 : Imp [] 716 7 := imp_okE (e:=(716,7)) (E:=[]) (Q:=refs716) (Or.inl rfl) (by decide +kernel) refs716ok
def refs721 : List (Nat × Nat) := [(725, 6), (729, 6)]
theorem refs721ok : ∀ e∈refs721, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs721,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res725
  · exact res729
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res721 : Imp [] 721 7 := imp_okE (e:=(721,7)) (E:=[]) (Q:=refs721) (Or.inl rfl) (by decide +kernel) refs721ok
def refs722 : List (Nat × Nat) := [(730, 6), (754, 6)]
theorem refs722ok : ∀ e∈refs722, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs722,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res730
  · exact res754
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res722 : Imp [] 722 7 := imp_okE (e:=(722,7)) (E:=[]) (Q:=refs722) (Or.inl rfl) (by decide +kernel) refs722ok
def refs724 : List (Nat × Nat) := [(725, 6), (732, 6)]
theorem refs724ok : ∀ e∈refs724, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs724,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res725
  · exact res732
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res724 : Imp [] 724 7 := imp_okE (e:=(724,7)) (E:=[]) (Q:=refs724) (Or.inl rfl) (by decide +kernel) refs724ok
def refs737 : List (Nat × Nat) := [(739, 6), (741, 6)]
theorem refs737ok : ∀ e∈refs737, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs737,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res739
  · exact res741
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res737 : Imp [] 737 7 := imp_okE (e:=(737,7)) (E:=[]) (Q:=refs737) (Or.inl rfl) (by decide +kernel) refs737ok
def refs740 : List (Nat × Nat) := [(741, 6), (742, 6), (748, 6)]
theorem refs740ok : ∀ e∈refs740, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs740,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res741
  · exact res742
  · exact res748
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res740 : Imp [] 740 7 := imp_okE (e:=(740,7)) (E:=[]) (Q:=refs740) (Or.inl rfl) (by decide +kernel) refs740ok
def refs744 : List (Nat × Nat) := [(746, 6), (748, 6), (760, 6)]
theorem refs744ok : ∀ e∈refs744, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs744,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res746
  · exact res748
  · exact res760
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res744 : Imp [] 744 7 := imp_okE (e:=(744,7)) (E:=[]) (Q:=refs744) (Or.inl rfl) (by decide +kernel) refs744ok
def refs752 : List (Nat × Nat) := [(754, 6), (760, 6)]
theorem refs752ok : ∀ e∈refs752, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs752,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res754
  · exact res760
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res752 : Imp [] 752 7 := imp_okE (e:=(752,7)) (E:=[]) (Q:=refs752) (Or.inl rfl) (by decide +kernel) refs752ok
def refs810 : List (Nat × Nat) := [(874, 6)]
theorem refs810ok : ∀ e∈refs810, Imp [] e.1 e.2 := one1 res874
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res810 : Imp [] 810 7 := imp_okE (e:=(810,7)) (E:=[]) (Q:=refs810) (Or.inl rfl) (by decide +kernel) refs810ok
def refs812 : List (Nat × Nat) := [(876, 6)]
theorem refs812ok : ∀ e∈refs812, Imp [] e.1 e.2 := one1 res876
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res812 : Imp [] 812 7 := imp_okE (e:=(812,7)) (E:=[]) (Q:=refs812) (Or.inl rfl) (by decide +kernel) refs812ok
def refs818 : List (Nat × Nat) := [(946, 6)]
theorem refs818ok : ∀ e∈refs818, Imp [] e.1 e.2 := one1 res946
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res818 : Imp [] 818 7 := imp_okE (e:=(818,7)) (E:=[]) (Q:=refs818) (Or.inl rfl) (by decide +kernel) refs818ok
def refs844 : List (Nat × Nat) := [(876, 6)]
theorem refs844ok : ∀ e∈refs844, Imp [] e.1 e.2 := one1 res876
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res844 : Imp [] 844 7 := imp_okE (e:=(844,7)) (E:=[]) (Q:=refs844) (Or.inl rfl) (by decide +kernel) refs844ok
def refs865 : List (Nat × Nat) := [(867, 6), (869, 6)]
theorem refs865ok : ∀ e∈refs865, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs865,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res867
  · exact res869
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res865 : Imp [] 865 7 := imp_okE (e:=(865,7)) (E:=[]) (Q:=refs865) (Or.inl rfl) (by decide +kernel) refs865ok
def refs866 : List (Nat × Nat) := [(867, 6), (874, 6)]
theorem refs866ok : ∀ e∈refs866, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs866,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res867
  · exact res874
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res866 : Imp [] 866 7 := imp_okE (e:=(866,7)) (E:=[]) (Q:=refs866) (Or.inl rfl) (by decide +kernel) refs866ok
def refs872 : List (Nat × Nat) := [(874, 6), (876, 6)]
theorem refs872ok : ∀ e∈refs872, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs872,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res874
  · exact res876
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res872 : Imp [] 872 7 := imp_okE (e:=(872,7)) (E:=[]) (Q:=refs872) (Or.inl rfl) (by decide +kernel) refs872ok
def refs902 : List (Nat × Nat) := [(934, 6)]
theorem refs902ok : ∀ e∈refs902, Imp [] e.1 e.2 := one1 res934
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res902 : Imp [] 902 7 := imp_okE (e:=(902,7)) (E:=[]) (Q:=refs902) (Or.inl rfl) (by decide +kernel) refs902ok
def refs914 : List (Nat × Nat) := [(946, 6)]
theorem refs914ok : ∀ e∈refs914, Imp [] e.1 e.2 := one1 res946
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res914 : Imp [] 914 7 := imp_okE (e:=(914,7)) (E:=[]) (Q:=refs914) (Or.inl rfl) (by decide +kernel) refs914ok
def refs930 : List (Nat × Nat) := [(934, 6), (946, 6)]
theorem refs930ok : ∀ e∈refs930, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs930,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res934
  · exact res946
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res930 : Imp [] 930 7 := imp_okE (e:=(930,7)) (E:=[]) (Q:=refs930) (Or.inl rfl) (by decide +kernel) refs930ok
def refs932 : List (Nat × Nat) := [(934, 6)]
theorem refs932ok : ∀ e∈refs932, Imp [] e.1 e.2 := one1 res934
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res932 : Imp [] 932 7 := imp_okE (e:=(932,7)) (E:=[]) (Q:=refs932) (Or.inl rfl) (by decide +kernel) refs932ok
def refs944 : List (Nat × Nat) := [(946, 6)]
theorem refs944ok : ∀ e∈refs944, Imp [] e.1 e.2 := one1 res946
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res944 : Imp [] 944 7 := imp_okE (e:=(944,7)) (E:=[]) (Q:=refs944) (Or.inl rfl) (by decide +kernel) refs944ok
def refs1114 : List (Nat × Nat) := [(1242, 6)]
theorem refs1114ok : ∀ e∈refs1114, Imp [] e.1 e.2 := one1 res1242
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1114 : Imp [] 1114 7 := imp_okE (e:=(1114,7)) (E:=[]) (Q:=refs1114) (Or.inl rfl) (by decide +kernel) refs1114ok
def refs1144 : List (Nat × Nat) := [(1272, 6)]
theorem refs1144ok : ∀ e∈refs1144, Imp [] e.1 e.2 := one1 res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1144 : Imp [] 1144 7 := imp_okE (e:=(1144,7)) (E:=[]) (Q:=refs1144) (Or.inl rfl) (by decide +kernel) refs1144ok
def refs1180 : List (Nat × Nat) := [(1244, 6), (1692, 6)]
theorem refs1180ok : ∀ e∈refs1180, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1180,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1244
  · exact res1692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1180 : Imp [] 1180 7 := imp_okE (e:=(1180,7)) (E:=[]) (Q:=refs1180) (Or.inl rfl) (by decide +kernel) refs1180ok
def refs1208 : List (Nat × Nat) := [(1272, 6)]
theorem refs1208ok : ∀ e∈refs1208, Imp [] e.1 e.2 := one1 res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1208 : Imp [] 1208 7 := imp_okE (e:=(1208,7)) (E:=[]) (Q:=refs1208) (Or.inl rfl) (by decide +kernel) refs1208ok
def refs1225 : List (Nat × Nat) := [(1241, 6)]
theorem refs1225ok : ∀ e∈refs1225, Imp [] e.1 e.2 := one1 res1241
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1225 : Imp [] 1225 7 := imp_okE (e:=(1225,7)) (E:=[]) (Q:=refs1225) (Or.inl rfl) (by decide +kernel) refs1225ok
def refs1226 : List (Nat × Nat) := [(1242, 6)]
theorem refs1226ok : ∀ e∈refs1226, Imp [] e.1 e.2 := one1 res1242
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1226 : Imp [] 1226 7 := imp_okE (e:=(1226,7)) (E:=[]) (Q:=refs1226) (Or.inl rfl) (by decide +kernel) refs1226ok
def refs1228 : List (Nat × Nat) := [(1244, 6)]
theorem refs1228ok : ∀ e∈refs1228, Imp [] e.1 e.2 := one1 res1244
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1228 : Imp [] 1228 7 := imp_okE (e:=(1228,7)) (E:=[]) (Q:=refs1228) (Or.inl rfl) (by decide +kernel) refs1228ok
def refs1234 : List (Nat × Nat) := [(1242, 6)]
theorem refs1234ok : ∀ e∈refs1234, Imp [] e.1 e.2 := one1 res1242
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1234 : Imp [] 1234 7 := imp_okE (e:=(1234,7)) (E:=[]) (Q:=refs1234) (Or.inl rfl) (by decide +kernel) refs1234ok
def refs1256 : List (Nat × Nat) := [(1272, 6)]
theorem refs1256ok : ∀ e∈refs1256, Imp [] e.1 e.2 := one1 res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1256 : Imp [] 1256 7 := imp_okE (e:=(1256,7)) (E:=[]) (Q:=refs1256) (Or.inl rfl) (by decide +kernel) refs1256ok
def refs1264 : List (Nat × Nat) := [(1272, 6)]
theorem refs1264ok : ∀ e∈refs1264, Imp [] e.1 e.2 := one1 res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1264 : Imp [] 1264 7 := imp_okE (e:=(1264,7)) (E:=[]) (Q:=refs1264) (Or.inl rfl) (by decide +kernel) refs1264ok
def refs1674 : List (Nat × Nat) := [(1690, 6)]
theorem refs1674ok : ∀ e∈refs1674, Imp [] e.1 e.2 := one1 res1690
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1674 : Imp [] 1674 7 := imp_okE (e:=(1674,7)) (E:=[]) (Q:=refs1674) (Or.inl rfl) (by decide +kernel) refs1674ok
def refs1676 : List (Nat × Nat) := [(1692, 6)]
theorem refs1676ok : ∀ e∈refs1676, Imp [] e.1 e.2 := one1 res1692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1676 : Imp [] 1676 7 := imp_okE (e:=(1676,7)) (E:=[]) (Q:=refs1676) (Or.inl rfl) (by decide +kernel) refs1676ok
def refs1682 : List (Nat × Nat) := [(1690, 6)]
theorem refs1682ok : ∀ e∈refs1682, Imp [] e.1 e.2 := one1 res1690
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1682 : Imp [] 1682 7 := imp_okE (e:=(1682,7)) (E:=[]) (Q:=refs1682) (Or.inl rfl) (by decide +kernel) refs1682ok
def refs1684 : List (Nat × Nat) := [(1692, 6)]
theorem refs1684ok : ∀ e∈refs1684, Imp [] e.1 e.2 := one1 res1692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1684 : Imp [] 1684 7 := imp_okE (e:=(1684,7)) (E:=[]) (Q:=refs1684) (Or.inl rfl) (by decide +kernel) refs1684ok
def refs1688 : List (Nat × Nat) := [(1690, 6), (1692, 6)]
theorem refs1688ok : ∀ e∈refs1688, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1688,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1690
  · exact res1692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1688 : Imp [] 1688 7 := imp_okE (e:=(1688,7)) (E:=[]) (Q:=refs1688) (Or.inl rfl) (by decide +kernel) refs1688ok
def refs2189 : List (Nat × Nat) := [(2253, 6), (2701, 6)]
theorem refs2189ok : ∀ e∈refs2189, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2189,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2253
  · exact res2701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2189 : Imp [] 2189 7 := imp_okE (e:=(2189,7)) (E:=[]) (Q:=refs2189) (Or.inl rfl) (by decide +kernel) refs2189ok
def refs2201 : List (Nat × Nat) := [(2713, 6), (3225, 6)]
theorem refs2201ok : ∀ e∈refs2201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2713
  · exact res3225
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2201 : Imp [] 2201 7 := imp_okE (e:=(2201,7)) (E:=[]) (Q:=refs2201) (Or.inl rfl) (by decide +kernel) refs2201ok
def refs2217 : List (Nat × Nat) := [(2281, 6)]
theorem refs2217ok : ∀ e∈refs2217, Imp [] e.1 e.2 := one1 res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2217 : Imp [] 2217 7 := imp_okE (e:=(2217,7)) (E:=[]) (Q:=refs2217) (Or.inl rfl) (by decide +kernel) refs2217ok
def refs2249 : List (Nat × Nat) := [(2253, 6), (2281, 6)]
theorem refs2249ok : ∀ e∈refs2249, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2249,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2253
  · exact res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2249 : Imp [] 2249 7 := imp_okE (e:=(2249,7)) (E:=[]) (Q:=refs2249) (Or.inl rfl) (by decide +kernel) refs2249ok
def refs2252 : List (Nat × Nat) := [(2253, 6)]
theorem refs2252ok : ∀ e∈refs2252, Imp [] e.1 e.2 := one1 res2253
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2252 : Imp [] 2252 7 := imp_okE (e:=(2252,7)) (E:=[]) (Q:=refs2252) (Or.inl rfl) (by decide +kernel) refs2252ok
def refs2280 : List (Nat × Nat) := [(2281, 6)]
theorem refs2280ok : ∀ e∈refs2280, Imp [] e.1 e.2 := one1 res2281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2280 : Imp [] 2280 7 := imp_okE (e:=(2280,7)) (E:=[]) (Q:=refs2280) (Or.inl rfl) (by decide +kernel) refs2280ok
def refs2345 : List (Nat × Nat) := [(2409, 6)]
theorem refs2345ok : ∀ e∈refs2345, Imp [] e.1 e.2 := one1 res2409
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2345 : Imp [] 2345 7 := imp_okE (e:=(2345,7)) (E:=[]) (Q:=refs2345) (Or.inl rfl) (by decide +kernel) refs2345ok
def refs2348 : List (Nat × Nat) := [(2412, 6)]
theorem refs2348ok : ∀ e∈refs2348, Imp [] e.1 e.2 := one1 res2412
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2348 : Imp [] 2348 7 := imp_okE (e:=(2348,7)) (E:=[]) (Q:=refs2348) (Or.inl rfl) (by decide +kernel) refs2348ok
def refs2353 : List (Nat × Nat) := [(2481, 6)]
theorem refs2353ok : ∀ e∈refs2353, Imp [] e.1 e.2 := one1 res2481
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2353 : Imp [] 2353 7 := imp_okE (e:=(2353,7)) (E:=[]) (Q:=refs2353) (Or.inl rfl) (by decide +kernel) refs2353ok
def refs2380 : List (Nat × Nat) := [(2412, 6)]
theorem refs2380ok : ∀ e∈refs2380, Imp [] e.1 e.2 := one1 res2412
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2380 : Imp [] 2380 7 := imp_okE (e:=(2380,7)) (E:=[]) (Q:=refs2380) (Or.inl rfl) (by decide +kernel) refs2380ok
def refs2401 : List (Nat × Nat) := [(2403, 6), (2409, 6)]
theorem refs2401ok : ∀ e∈refs2401, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2401,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2403
  · exact res2409
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2401 : Imp [] 2401 7 := imp_okE (e:=(2401,7)) (E:=[]) (Q:=refs2401) (Or.inl rfl) (by decide +kernel) refs2401ok
def refs2402 : List (Nat × Nat) := [(2403, 6), (2406, 6)]
theorem refs2402ok : ∀ e∈refs2402, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2402,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2403
  · exact res2406
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2402 : Imp [] 2402 7 := imp_okE (e:=(2402,7)) (E:=[]) (Q:=refs2402) (Or.inl rfl) (by decide +kernel) refs2402ok
def refs2408 : List (Nat × Nat) := [(2409, 6), (2412, 6)]
theorem refs2408ok : ∀ e∈refs2408, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2408,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2409
  · exact res2412
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2408 : Imp [] 2408 7 := imp_okE (e:=(2408,7)) (E:=[]) (Q:=refs2408) (Or.inl rfl) (by decide +kernel) refs2408ok
def refs2465 : List (Nat × Nat) := [(2469, 6), (2481, 6)]
theorem refs2465ok : ∀ e∈refs2465, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2465,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2469
  · exact res2481
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2465 : Imp [] 2465 7 := imp_okE (e:=(2465,7)) (E:=[]) (Q:=refs2465) (Or.inl rfl) (by decide +kernel) refs2465ok
def refs2468 : List (Nat × Nat) := [(2469, 6)]
theorem refs2468ok : ∀ e∈refs2468, Imp [] e.1 e.2 := one1 res2469
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2468 : Imp [] 2468 7 := imp_okE (e:=(2468,7)) (E:=[]) (Q:=refs2468) (Or.inl rfl) (by decide +kernel) refs2468ok
def refs2480 : List (Nat × Nat) := [(2481, 6)]
theorem refs2480ok : ∀ e∈refs2480, Imp [] e.1 e.2 := one1 res2481
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2480 : Imp [] 2480 7 := imp_okE (e:=(2480,7)) (E:=[]) (Q:=refs2480) (Or.inl rfl) (by decide +kernel) refs2480ok
def refs2636 : List (Nat × Nat) := [(2637, 6), (2668, 6)]
theorem refs2636ok : ∀ e∈refs2636, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2636,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2637
  · exact res2668
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2636 : Imp [] 2636 7 := imp_okE (e:=(2636,7)) (E:=[]) (Q:=refs2636) (Or.inl rfl) (by decide +kernel) refs2636ok
def refs2664 : List (Nat × Nat) := [(2668, 6)]
theorem refs2664ok : ∀ e∈refs2664, Imp [] e.1 e.2 := one1 res2668
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2664 : Imp [] 2664 7 := imp_okE (e:=(2664,7)) (E:=[]) (Q:=refs2664) (Or.inl rfl) (by decide +kernel) refs2664ok
def refs2691 : List (Nat × Nat) := [(2695, 6), (2723, 6)]
theorem refs2691ok : ∀ e∈refs2691, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2691,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2695
  · exact res2723
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2691 : Imp [] 2691 7 := imp_okE (e:=(2691,7)) (E:=[]) (Q:=refs2691) (Or.inl rfl) (by decide +kernel) refs2691ok
def refs2694 : List (Nat × Nat) := [(2695, 6)]
theorem refs2694ok : ∀ e∈refs2694, Imp [] e.1 e.2 := one1 res2695
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2694 : Imp [] 2694 7 := imp_okE (e:=(2694,7)) (E:=[]) (Q:=refs2694) (Or.inl rfl) (by decide +kernel) refs2694ok
def refs2697 : List (Nat × Nat) := [(2701, 6), (2713, 6)]
theorem refs2697ok : ∀ e∈refs2697, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2697,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2701
  · exact res2713
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2697 : Imp [] 2697 7 := imp_okE (e:=(2697,7)) (E:=[]) (Q:=refs2697) (Or.inl rfl) (by decide +kernel) refs2697ok
def refs2700 : List (Nat × Nat) := [(2701, 6)]
theorem refs2700ok : ∀ e∈refs2700, Imp [] e.1 e.2 := one1 res2701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2700 : Imp [] 2700 7 := imp_okE (e:=(2700,7)) (E:=[]) (Q:=refs2700) (Or.inl rfl) (by decide +kernel) refs2700ok
def refs2705 : List (Nat × Nat) := [(2709, 6), (2713, 6)]
theorem refs2705ok : ∀ e∈refs2705, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2705,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2709
  · exact res2713
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2705 : Imp [] 2705 7 := imp_okE (e:=(2705,7)) (E:=[]) (Q:=refs2705) (Or.inl rfl) (by decide +kernel) refs2705ok
def refs2708 : List (Nat × Nat) := [(2709, 6)]
theorem refs2708ok : ∀ e∈refs2708, Imp [] e.1 e.2 := one1 res2709
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2708 : Imp [] 2708 7 := imp_okE (e:=(2708,7)) (E:=[]) (Q:=refs2708) (Or.inl rfl) (by decide +kernel) refs2708ok
def refs2712 : List (Nat × Nat) := [(2713, 6)]
theorem refs2712ok : ∀ e∈refs2712, Imp [] e.1 e.2 := one1 res2713
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2712 : Imp [] 2712 7 := imp_okE (e:=(2712,7)) (E:=[]) (Q:=refs2712) (Or.inl rfl) (by decide +kernel) refs2712ok
def refs2721 : List (Nat × Nat) := [(2723, 6), (2725, 6)]
theorem refs2721ok : ∀ e∈refs2721, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2721,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2723
  · exact res2725
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2721 : Imp [] 2721 7 := imp_okE (e:=(2721,7)) (E:=[]) (Q:=refs2721) (Or.inl rfl) (by decide +kernel) refs2721ok
def refs2722 : List (Nat × Nat) := [(2723, 6)]
theorem refs2722ok : ∀ e∈refs2722, Imp [] e.1 e.2 := one1 res2723
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2722 : Imp [] 2722 7 := imp_okE (e:=(2722,7)) (E:=[]) (Q:=refs2722) (Or.inl rfl) (by decide +kernel) refs2722ok
def refs2724 : List (Nat × Nat) := [(2725, 6)]
theorem refs2724ok : ∀ e∈refs2724, Imp [] e.1 e.2 := one1 res2725
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2724 : Imp [] 2724 7 := imp_okE (e:=(2724,7)) (E:=[]) (Q:=refs2724) (Or.inl rfl) (by decide +kernel) refs2724ok
def refs2849 : List (Nat × Nat) := [(2851, 6), (2853, 6)]
theorem refs2849ok : ∀ e∈refs2849, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2849,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2851
  · exact res2853
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2849 : Imp [] 2849 7 := imp_okE (e:=(2849,7)) (E:=[]) (Q:=refs2849) (Or.inl rfl) (by decide +kernel) refs2849ok
def refs2850 : List (Nat × Nat) := [(2851, 6), (2854, 6)]
theorem refs2850ok : ∀ e∈refs2850, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2850,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2851
  · exact res2854
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2850 : Imp [] 2850 7 := imp_okE (e:=(2850,7)) (E:=[]) (Q:=refs2850) (Or.inl rfl) (by decide +kernel) refs2850ok
def refs3209 : List (Nat × Nat) := [(3225, 6)]
theorem refs3209ok : ∀ e∈refs3209, Imp [] e.1 e.2 := one1 res3225
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3209 : Imp [] 3209 7 := imp_okE (e:=(3209,7)) (E:=[]) (Q:=refs3209) (Or.inl rfl) (by decide +kernel) refs3209ok
def refs3224 : List (Nat × Nat) := [(3225, 6)]
theorem refs3224ok : ∀ e∈refs3224, Imp [] e.1 e.2 := one1 res3225
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3224 : Imp [] 3224 7 := imp_okE (e:=(3224,7)) (E:=[]) (Q:=refs3224) (Or.inl rfl) (by decide +kernel) refs3224ok
def refs709 : List (Nat × Nat) := [(711, 6), (717, 6), (725, 6), (741, 6)]
theorem refs709ok : ∀ e∈refs709, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs709,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res711
  · exact res717
  · exact res725
  · exact res741
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res709 : Imp [] 709 8 := imp_okE (e:=(709,8)) (E:=[]) (Q:=refs709) (Or.inl rfl) (by decide +kernel) refs709ok
def refs728 : List (Nat × Nat) := [(729, 6), (730, 6), (732, 6), (760, 6)]
theorem refs728ok : ∀ e∈refs728, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs728,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res729
  · exact res730
  · exact res732
  · exact res760
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res728 : Imp [] 728 8 := imp_okE (e:=(728,8)) (E:=[]) (Q:=refs728) (Or.inl rfl) (by decide +kernel) refs728ok
def refs738 : List (Nat × Nat) := [(739, 6), (742, 6), (746, 6), (754, 6)]
theorem refs738ok : ∀ e∈refs738, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs738,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res739
  · exact res742
  · exact res746
  · exact res754
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res738 : Imp [] 738 8 := imp_okE (e:=(738,8)) (E:=[]) (Q:=refs738) (Or.inl rfl) (by decide +kernel) refs738ok
def refs1240 : List (Nat × Nat) := [(1241, 6), (1242, 6), (1244, 6), (1272, 6)]
theorem refs1240ok : ∀ e∈refs1240, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1240,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1241
  · exact res1242
  · exact res1244
  · exact res1272
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1240 : Imp [] 1240 8 := imp_okE (e:=(1240,8)) (E:=[]) (Q:=refs1240) (Or.inl rfl) (by decide +kernel) refs1240ok
def refs2693 : List (Nat × Nat) := [(2695, 6), (2701, 6), (2709, 6), (2725, 6)]
theorem refs2693ok : ∀ e∈refs2693, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2693,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2695
  · exact res2701
  · exact res2709
  · exact res2725
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2693 : Imp [] 2693 8 := imp_okE (e:=(2693,8)) (E:=[]) (Q:=refs2693) (Or.inl rfl) (by decide +kernel) refs2693ok
def refs90 : List (Nat × Nat) := [(730, 6), (1242, 6), (2138, 6), (218, 7), (1114, 7)]
theorem refs90ok : ∀ e∈refs90, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs90,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res730
  · exact res1242
  · exact res2138
  · exact res218
  · exact res1114
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res90 : Imp [] 90 8 := imp_okE (e:=(90,8)) (E:=[]) (Q:=refs90) (Or.inl rfl) (by decide +kernel) refs90ok
def refs92 : List (Nat × Nat) := [(732, 6), (1244, 6), (2140, 6), (220, 7), (604, 7)]
theorem refs92ok : ∀ e∈refs92, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs92,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res732
  · exact res1244
  · exact res2140
  · exact res220
  · exact res604
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res92 : Imp [] 92 8 := imp_okE (e:=(92,8)) (E:=[]) (Q:=refs92) (Or.inl rfl) (by decide +kernel) refs92ok
def refs106 : List (Nat × Nat) := [(746, 6), (874, 6), (2154, 6), (234, 7), (362, 7), (618, 7)]
theorem refs106ok : ∀ e∈refs106, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs106,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res746
  · exact res874
  · exact res2154
  · exact res234
  · exact res362
  · exact res618
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res106 : Imp [] 106 8 := imp_okE (e:=(106,8)) (E:=[]) (Q:=refs106) (Or.inl rfl) (by decide +kernel) refs106ok
def refs120 : List (Nat × Nat) := [(504, 6), (760, 6), (1272, 6), (2168, 6), (248, 7), (376, 7), (632, 7), (1144, 7)]
theorem refs120ok : ∀ e∈refs120, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs120,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res504
  · exact res760
  · exact res1272
  · exact res2168
  · exact res248
  · exact res376
  · exact res632
  · exact res1144
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res120 : Imp [] 120 8 := imp_okE (e:=(120,8)) (E:=[]) (Q:=refs120) (Or.inl rfl) (by decide +kernel) refs120ok
def refs153 : List (Nat × Nat) := [(729, 6), (1241, 6), (2713, 6), (3225, 6), (217, 7), (2201, 7)]
theorem refs153ok : ∀ e∈refs153, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs153,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res729
  · exact res1241
  · exact res2713
  · exact res3225
  · exact res217
  · exact res2201
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res153 : Imp [] 153 8 := imp_okE (e:=(153,8)) (E:=[]) (Q:=refs153) (Or.inl rfl) (by decide +kernel) refs153ok
def refs184 : List (Nat × Nat) := [(504, 6), (760, 6), (1272, 6), (248, 7), (696, 7), (1208, 7)]
theorem refs184ok : ∀ e∈refs184, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs184,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res504
  · exact res760
  · exact res1272
  · exact res248
  · exact res696
  · exact res1208
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res184 : Imp [] 184 8 := imp_okE (e:=(184,8)) (E:=[]) (Q:=refs184) (Or.inl rfl) (by decide +kernel) refs184ok
def refs201 : List (Nat × Nat) := [(717, 6), (729, 6), (205, 7), (217, 7), (233, 7), (713, 7), (1225, 7), (2249, 7)]
theorem refs201ok : ∀ e∈refs201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res717
  · exact res729
  · exact res205
  · exact res217
  · exact res233
  · exact res713
  · exact res1225
  · exact res2249
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res201 : Imp [] 201 8 := imp_okE (e:=(201,8)) (E:=[]) (Q:=refs201) (Or.inl rfl) (by decide +kernel) refs201ok
def refs202 : List (Nat × Nat) := [(203, 6), (730, 6), (746, 6), (1242, 6), (218, 7), (234, 7), (714, 7), (1226, 7)]
theorem refs202ok : ∀ e∈refs202, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs202,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res203
  · exact res730
  · exact res746
  · exact res1242
  · exact res218
  · exact res234
  · exact res714
  · exact res1226
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res202 : Imp [] 202 8 := imp_okE (e:=(202,8)) (E:=[]) (Q:=refs202) (Or.inl rfl) (by decide +kernel) refs202ok
def refs240 : List (Nat × Nat) := [(497, 6), (498, 6), (241, 7), (242, 7), (248, 7), (496, 7), (752, 7), (1264, 7)]
theorem refs240ok : ∀ e∈refs240, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs240,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res497
  · exact res498
  · exact res241
  · exact res242
  · exact res248
  · exact res496
  · exact res752
  · exact res1264
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res240 : Imp [] 240 8 := imp_okE (e:=(240,8)) (E:=[]) (Q:=refs240) (Or.inl rfl) (by decide +kernel) refs240ok
def refs300 : List (Nat × Nat) := [(492, 6), (876, 6), (2412, 6), (364, 7), (812, 7), (2348, 7)]
theorem refs300ok : ∀ e∈refs300, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs300,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res492
  · exact res876
  · exact res2412
  · exact res364
  · exact res812
  · exact res2348
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res300 : Imp [] 300 8 := imp_okE (e:=(300,8)) (E:=[]) (Q:=refs300) (Or.inl rfl) (by decide +kernel) refs300ok
def refs329 : List (Nat × Nat) := [(457, 6), (841, 6), (2409, 6), (361, 7)]
theorem refs329ok : ∀ e∈refs329, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs329,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res457
  · exact res841
  · exact res2409
  · exact res361
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res329 : Imp [] 329 8 := imp_okE (e:=(329,8)) (E:=[]) (Q:=refs329) (Or.inl rfl) (by decide +kernel) refs329ok
def refs330 : List (Nat × Nat) := [(458, 6), (874, 6), (2378, 6), (362, 7)]
theorem refs330ok : ∀ e∈refs330, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs330,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res458
  · exact res874
  · exact res2378
  · exact res362
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res330 : Imp [] 330 8 := imp_okE (e:=(330,8)) (E:=[]) (Q:=refs330) (Or.inl rfl) (by decide +kernel) refs330ok
def refs332 : List (Nat × Nat) := [(492, 6), (876, 6), (2412, 6), (364, 7), (460, 7), (844, 7), (2380, 7)]
theorem refs332ok : ∀ e∈refs332, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs332,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res492
  · exact res876
  · exact res2412
  · exact res364
  · exact res460
  · exact res844
  · exact res2380
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res332 : Imp [] 332 8 := imp_okE (e:=(332,8)) (E:=[]) (Q:=refs332) (Or.inl rfl) (by decide +kernel) refs332ok
def refs356 : List (Nat × Nat) := [(485, 6), (486, 6), (492, 6), (869, 6), (876, 6), (2406, 6), (364, 7), (484, 7)]
theorem refs356ok : ∀ e∈refs356, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs356,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res486
  · exact res492
  · exact res869
  · exact res876
  · exact res2406
  · exact res364
  · exact res484
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res356 : Imp [] 356 8 := imp_okE (e:=(356,8)) (E:=[]) (Q:=refs356) (Or.inl rfl) (by decide +kernel) refs356ok
def refs368 : List (Nat × Nat) := [(497, 6), (498, 6), (504, 6), (369, 7), (370, 7), (376, 7), (496, 7)]
theorem refs368ok : ∀ e∈refs368, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs368,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res497
  · exact res498
  · exact res504
  · exact res369
  · exact res370
  · exact res376
  · exact res496
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res368 : Imp [] 368 8 := imp_okE (e:=(368,8)) (E:=[]) (Q:=refs368) (Or.inl rfl) (by decide +kernel) refs368ok
def refs464 : List (Nat × Nat) := [(468, 6), (497, 6), (498, 6), (504, 6), (465, 7), (466, 7), (472, 7), (496, 7)]
theorem refs464ok : ∀ e∈refs464, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs464,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res468
  · exact res497
  · exact res498
  · exact res504
  · exact res465
  · exact res466
  · exact res472
  · exact res496
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res464 : Imp [] 464 8 := imp_okE (e:=(464,8)) (E:=[]) (Q:=refs464) (Or.inl rfl) (by decide +kernel) refs464ok
def refs480 : List (Nat × Nat) := [(485, 6), (486, 6), (492, 6), (497, 6), (481, 7), (482, 7), (484, 7), (496, 7)]
theorem refs480ok : ∀ e∈refs480, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs480,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res486
  · exact res492
  · exact res497
  · exact res481
  · exact res482
  · exact res484
  · exact res496
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res480 : Imp [] 480 8 := imp_okE (e:=(480,8)) (E:=[]) (Q:=refs480) (Or.inl rfl) (by decide +kernel) refs480ok
def refs588 : List (Nat × Nat) := [(717, 6), (732, 6), (589, 7), (604, 7), (620, 7), (716, 7), (844, 7), (2636, 7)]
theorem refs588ok : ∀ e∈refs588, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs588,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res717
  · exact res732
  · exact res589
  · exact res604
  · exact res620
  · exact res716
  · exact res844
  · exact res2636
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res588 : Imp [] 588 8 := imp_okE (e:=(588,8)) (E:=[]) (Q:=refs588) (Or.inl rfl) (by decide +kernel) refs588ok
def refs616 : List (Nat × Nat) := [(746, 6), (748, 6), (618, 7), (620, 7), (632, 7), (744, 7), (872, 7), (2664, 7)]
theorem refs616ok : ∀ e∈refs616, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs616,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res746
  · exact res748
  · exact res618
  · exact res620
  · exact res632
  · exact res744
  · exact res872
  · exact res2664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res616 : Imp [] 616 8 := imp_okE (e:=(616,8)) (E:=[]) (Q:=refs616) (Or.inl rfl) (by decide +kernel) refs616ok
def refs646 : List (Nat × Nat) := [(654, 6), (711, 6), (742, 6), (934, 6), (2695, 6), (710, 7), (902, 7), (2694, 7)]
theorem refs646ok : ∀ e∈refs646, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs646,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res654
  · exact res711
  · exact res742
  · exact res934
  · exact res2695
  · exact res710
  · exact res902
  · exact res2694
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res646 : Imp [] 646 8 := imp_okE (e:=(646,8)) (E:=[]) (Q:=refs646) (Or.inl rfl) (by decide +kernel) refs646ok
def refs650 : List (Nat × Nat) := [(651, 6), (730, 6), (746, 6), (1690, 6), (666, 7), (682, 7), (714, 7), (1674, 7)]
theorem refs650ok : ∀ e∈refs650, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs650,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res651
  · exact res730
  · exact res746
  · exact res1690
  · exact res666
  · exact res682
  · exact res714
  · exact res1674
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res650 : Imp [] 650 8 := imp_okE (e:=(650,8)) (E:=[]) (Q:=refs650) (Or.inl rfl) (by decide +kernel) refs650ok
def refs660 : List (Nat × Nat) := [(662, 6), (725, 6), (732, 6), (1692, 6), (2709, 6), (724, 7), (1684, 7), (2708, 7)]
theorem refs660ok : ∀ e∈refs660, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs660,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res662
  · exact res725
  · exact res732
  · exact res1692
  · exact res2709
  · exact res724
  · exact res1684
  · exact res2708
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res660 : Imp [] 660 8 := imp_okE (e:=(660,8)) (E:=[]) (Q:=refs660) (Or.inl rfl) (by decide +kernel) refs660ok
def refs680 : List (Nat × Nat) := [(746, 6), (748, 6), (760, 6), (682, 7), (696, 7), (744, 7)]
theorem refs680ok : ∀ e∈refs680, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs680,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res746
  · exact res748
  · exact res760
  · exact res682
  · exact res696
  · exact res744
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res680 : Imp [] 680 8 := imp_okE (e:=(680,8)) (E:=[]) (Q:=refs680) (Or.inl rfl) (by decide +kernel) refs680ok
def refs688 : List (Nat × Nat) := [(689, 6), (754, 6), (760, 6), (946, 6), (690, 7), (696, 7), (752, 7), (944, 7)]
theorem refs688ok : ∀ e∈refs688, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs688,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res689
  · exact res754
  · exact res760
  · exact res946
  · exact res690
  · exact res696
  · exact res752
  · exact res944
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res688 : Imp [] 688 8 := imp_okE (e:=(688,8)) (E:=[]) (Q:=refs688) (Or.inl rfl) (by decide +kernel) refs688ok
def refs804 : List (Nat × Nat) := [(869, 6), (876, 6), (934, 6), (2853, 6), (2854, 6), (812, 7), (932, 7)]
theorem refs804ok : ∀ e∈refs804, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs804,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res869
  · exact res876
  · exact res934
  · exact res2853
  · exact res2854
  · exact res812
  · exact res932
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res804 : Imp [] 804 8 := imp_okE (e:=(804,8)) (E:=[]) (Q:=refs804) (Or.inl rfl) (by decide +kernel) refs804ok
def refs808 : List (Nat × Nat) := [(874, 6), (876, 6), (810, 7), (812, 7), (872, 7)]
theorem refs808ok : ∀ e∈refs808, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs808,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res874
  · exact res876
  · exact res810
  · exact res812
  · exact res872
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res808 : Imp [] 808 8 := imp_okE (e:=(808,8)) (E:=[]) (Q:=refs808) (Or.inl rfl) (by decide +kernel) refs808ok
def refs816 : List (Nat × Nat) := [(817, 6), (946, 6), (818, 7), (944, 7)]
theorem refs816ok : ∀ e∈refs816, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs816,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res817
  · exact res946
  · exact res818
  · exact res944
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res816 : Imp [] 816 8 := imp_okE (e:=(816,8)) (E:=[]) (Q:=refs816) (Or.inl rfl) (by decide +kernel) refs816ok
def refs840 : List (Nat × Nat) := [(841, 6), (874, 6), (876, 6), (844, 7), (872, 7)]
theorem refs840ok : ∀ e∈refs840, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs840,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res841
  · exact res874
  · exact res876
  · exact res844
  · exact res872
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res840 : Imp [] 840 8 := imp_okE (e:=(840,8)) (E:=[]) (Q:=refs840) (Or.inl rfl) (by decide +kernel) refs840ok
def refs864 : List (Nat × Nat) := [(867, 6), (869, 6), (874, 6), (876, 6), (992, 6), (865, 7), (866, 7), (872, 7)]
theorem refs864ok : ∀ e∈refs864, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs864,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res867
  · exact res869
  · exact res874
  · exact res876
  · exact res992
  · exact res865
  · exact res866
  · exact res872
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res864 : Imp [] 864 8 := imp_okE (e:=(864,8)) (E:=[]) (Q:=refs864) (Or.inl rfl) (by decide +kernel) refs864ok
def refs898 : List (Nat × Nat) := [(906, 6), (934, 6), (946, 6), (902, 7), (914, 7), (930, 7)]
theorem refs898ok : ∀ e∈refs898, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs898,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res906
  · exact res934
  · exact res946
  · exact res902
  · exact res914
  · exact res930
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res898 : Imp [] 898 8 := imp_okE (e:=(898,8)) (E:=[]) (Q:=refs898) (Or.inl rfl) (by decide +kernel) refs898ok
def refs900 : List (Nat × Nat) := [(934, 6), (902, 7), (932, 7)]
theorem refs900ok : ∀ e∈refs900, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs900,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res934
  · exact res902
  · exact res932
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res900 : Imp [] 900 8 := imp_okE (e:=(900,8)) (E:=[]) (Q:=refs900) (Or.inl rfl) (by decide +kernel) refs900ok
def refs912 : List (Nat × Nat) := [(946, 6), (914, 7), (944, 7)]
theorem refs912ok : ∀ e∈refs912, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs912,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res946
  · exact res914
  · exact res944
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res912 : Imp [] 912 8 := imp_okE (e:=(912,8)) (E:=[]) (Q:=refs912) (Or.inl rfl) (by decide +kernel) refs912ok
def refs928 : List (Nat × Nat) := [(934, 6), (946, 6), (992, 6), (930, 7), (932, 7), (944, 7)]
theorem refs928ok : ∀ e∈refs928, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs928,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res934
  · exact res946
  · exact res992
  · exact res930
  · exact res932
  · exact res944
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res928 : Imp [] 928 8 := imp_okE (e:=(928,8)) (E:=[]) (Q:=refs928) (Or.inl rfl) (by decide +kernel) refs928ok
def refs1098 : List (Nat × Nat) := [(1242, 6), (3146, 6), (1114, 7), (1226, 7)]
theorem refs1098ok : ∀ e∈refs1098, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1098,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1242
  · exact res3146
  · exact res1114
  · exact res1226
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1098 : Imp [] 1098 8 := imp_okE (e:=(1098,8)) (E:=[]) (Q:=refs1098) (Or.inl rfl) (by decide +kernel) refs1098ok
def refs1128 : List (Nat × Nat) := [(1272, 6), (1384, 6), (1144, 7), (1256, 7)]
theorem refs1128ok : ∀ e∈refs1128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1272
  · exact res1384
  · exact res1144
  · exact res1256
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1128 : Imp [] 1128 8 := imp_okE (e:=(1128,8)) (E:=[]) (Q:=refs1128) (Or.inl rfl) (by decide +kernel) refs1128ok
def refs1164 : List (Nat × Nat) := [(1244, 6), (1692, 6), (1180, 7), (1228, 7), (1676, 7)]
theorem refs1164ok : ∀ e∈refs1164, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1164,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res1244
  · exact res1692
  · exact res1180
  · exact res1228
  · exact res1676
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1164 : Imp [] 1164 8 := imp_okE (e:=(1164,8)) (E:=[]) (Q:=refs1164) (Or.inl rfl) (by decide +kernel) refs1164ok
def refs1666 : List (Nat × Nat) := [(1690, 6), (1674, 7), (1682, 7)]
theorem refs1666ok : ∀ e∈refs1666, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1666,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1690
  · exact res1674
  · exact res1682
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1666 : Imp [] 1666 8 := imp_okE (e:=(1666,8)) (E:=[]) (Q:=refs1666) (Or.inl rfl) (by decide +kernel) refs1666ok
def refs1668 : List (Nat × Nat) := [(1692, 6), (1676, 7), (1684, 7)]
theorem refs1668ok : ∀ e∈refs1668, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1668,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res1692
  · exact res1676
  · exact res1684
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1668 : Imp [] 1668 8 := imp_okE (e:=(1668,8)) (E:=[]) (Q:=refs1668) (Or.inl rfl) (by decide +kernel) refs1668ok
def refs1672 : List (Nat × Nat) := [(1690, 6), (1692, 6), (1736, 6), (1674, 7), (1676, 7), (1688, 7)]
theorem refs1672ok : ∀ e∈refs1672, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1672,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1690
  · exact res1692
  · exact res1736
  · exact res1674
  · exact res1676
  · exact res1688
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1672 : Imp [] 1672 8 := imp_okE (e:=(1672,8)) (E:=[]) (Q:=refs1672) (Or.inl rfl) (by decide +kernel) refs1672ok
def refs1680 : List (Nat × Nat) := [(1690, 6), (1692, 6), (1712, 6), (1682, 7), (1684, 7), (1688, 7)]
theorem refs1680ok : ∀ e∈refs1680, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1680,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1690
  · exact res1692
  · exact res1712
  · exact res1682
  · exact res1684
  · exact res1688
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1680 : Imp [] 1680 8 := imp_okE (e:=(1680,8)) (E:=[]) (Q:=refs1680) (Or.inl rfl) (by decide +kernel) refs1680ok
def refs2121 : List (Nat × Nat) := [(2123, 6), (2253, 6), (2281, 6), (2409, 6), (2637, 6), (2249, 7)]
theorem refs2121ok : ∀ e∈refs2121, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2123
  · exact res2253
  · exact res2281
  · exact res2409
  · exact res2637
  · exact res2249
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2121 : Imp [] 2121 8 := imp_okE (e:=(2121,8)) (E:=[]) (Q:=refs2121) (Or.inl rfl) (by decide +kernel) refs2121ok
def refs2124 : List (Nat × Nat) := [(2126, 6), (2253, 6), (2412, 6), (2637, 6), (2668, 6), (2252, 7), (2380, 7), (2636, 7)]
theorem refs2124ok : ∀ e∈refs2124, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2124,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2126
  · exact res2253
  · exact res2412
  · exact res2637
  · exact res2668
  · exact res2252
  · exact res2380
  · exact res2636
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2124 : Imp [] 2124 8 := imp_okE (e:=(2124,8)) (E:=[]) (Q:=refs2124) (Or.inl rfl) (by decide +kernel) refs2124ok
def refs2136 : List (Nat × Nat) := [(2138, 6), (2140, 6), (2168, 6), (2264, 6)]
theorem refs2136ok : ∀ e∈refs2136, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2136,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2138
  · exact res2140
  · exact res2168
  · exact res2264
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2136 : Imp [] 2136 8 := imp_okE (e:=(2136,8)) (E:=[]) (Q:=refs2136) (Or.inl rfl) (by decide +kernel) refs2136ok
def refs2152 : List (Nat × Nat) := [(2154, 6), (2281, 6), (2409, 6), (2412, 6), (2668, 6), (2280, 7), (2408, 7), (2664, 7)]
theorem refs2152ok : ∀ e∈refs2152, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2152,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2154
  · exact res2281
  · exact res2409
  · exact res2412
  · exact res2668
  · exact res2280
  · exact res2408
  · exact res2664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2152 : Imp [] 2152 8 := imp_okE (e:=(2152,8)) (E:=[]) (Q:=refs2152) (Or.inl rfl) (by decide +kernel) refs2152ok
def refs2185 : List (Nat × Nat) := [(2253, 6), (2281, 6), (2189, 7), (2201, 7), (2217, 7), (2249, 7), (2697, 7), (3209, 7)]
theorem refs2185ok : ∀ e∈refs2185, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2185,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2253
  · exact res2281
  · exact res2189
  · exact res2201
  · exact res2217
  · exact res2249
  · exact res2697
  · exact res3209
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2185 : Imp [] 2185 8 := imp_okE (e:=(2185,8)) (E:=[]) (Q:=refs2185) (Or.inl rfl) (by decide +kernel) refs2185ok
def refs2188 : List (Nat × Nat) := [(2253, 6), (2701, 6), (2189, 7), (2252, 7), (2700, 7)]
theorem refs2188ok : ∀ e∈refs2188, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2188,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res2253
  · exact res2701
  · exact res2189
  · exact res2252
  · exact res2700
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2188 : Imp [] 2188 8 := imp_okE (e:=(2188,8)) (E:=[]) (Q:=refs2188) (Or.inl rfl) (by decide +kernel) refs2188ok
def refs2200 : List (Nat × Nat) := [(2264, 6), (2713, 6), (3225, 6), (2201, 7), (2712, 7), (3224, 7)]
theorem refs2200ok : ∀ e∈refs2200, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2200,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2264
  · exact res2713
  · exact res3225
  · exact res2201
  · exact res2712
  · exact res3224
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2200 : Imp [] 2200 8 := imp_okE (e:=(2200,8)) (E:=[]) (Q:=refs2200) (Or.inl rfl) (by decide +kernel) refs2200ok
def refs2216 : List (Nat × Nat) := [(2281, 6), (2217, 7), (2280, 7)]
theorem refs2216ok : ∀ e∈refs2216, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2216,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res2281
  · exact res2217
  · exact res2280
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2216 : Imp [] 2216 8 := imp_okE (e:=(2216,8)) (E:=[]) (Q:=refs2216) (Or.inl rfl) (by decide +kernel) refs2216ok
def refs2248 : List (Nat × Nat) := [(2250, 6), (2253, 6), (2264, 6), (2281, 6), (2249, 7), (2252, 7), (2280, 7)]
theorem refs2248ok : ∀ e∈refs2248, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2248,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2250
  · exact res2253
  · exact res2264
  · exact res2281
  · exact res2249
  · exact res2252
  · exact res2280
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2248 : Imp [] 2248 8 := imp_okE (e:=(2248,8)) (E:=[]) (Q:=refs2248) (Or.inl rfl) (by decide +kernel) refs2248ok
def refs2340 : List (Nat × Nat) := [(2406, 6), (2412, 6), (2469, 6), (2853, 6), (2854, 6), (2348, 7), (2468, 7)]
theorem refs2340ok : ∀ e∈refs2340, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2340,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2406
  · exact res2412
  · exact res2469
  · exact res2853
  · exact res2854
  · exact res2348
  · exact res2468
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2340 : Imp [] 2340 8 := imp_okE (e:=(2340,8)) (E:=[]) (Q:=refs2340) (Or.inl rfl) (by decide +kernel) refs2340ok
def refs2344 : List (Nat × Nat) := [(2409, 6), (2412, 6), (2345, 7), (2348, 7), (2408, 7)]
theorem refs2344ok : ∀ e∈refs2344, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2344,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res2409
  · exact res2412
  · exact res2345
  · exact res2348
  · exact res2408
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2344 : Imp [] 2344 8 := imp_okE (e:=(2344,8)) (E:=[]) (Q:=refs2344) (Or.inl rfl) (by decide +kernel) refs2344ok
def refs2352 : List (Nat × Nat) := [(2354, 6), (2481, 6), (2353, 7), (2480, 7)]
theorem refs2352ok : ∀ e∈refs2352, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2352,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2354
  · exact res2481
  · exact res2353
  · exact res2480
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2352 : Imp [] 2352 8 := imp_okE (e:=(2352,8)) (E:=[]) (Q:=refs2352) (Or.inl rfl) (by decide +kernel) refs2352ok
def refs2376 : List (Nat × Nat) := [(2378, 6), (2409, 6), (2412, 6), (2380, 7), (2408, 7)]
theorem refs2376ok : ∀ e∈refs2376, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2376,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res2378
  · exact res2409
  · exact res2412
  · exact res2380
  · exact res2408
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2376 : Imp [] 2376 8 := imp_okE (e:=(2376,8)) (E:=[]) (Q:=refs2376) (Or.inl rfl) (by decide +kernel) refs2376ok
def refs2400 : List (Nat × Nat) := [(2403, 6), (2406, 6), (2409, 6), (2412, 6), (2528, 6), (2401, 7), (2402, 7), (2408, 7)]
theorem refs2400ok : ∀ e∈refs2400, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2400,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2403
  · exact res2406
  · exact res2409
  · exact res2412
  · exact res2528
  · exact res2401
  · exact res2402
  · exact res2408
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2400 : Imp [] 2400 8 := imp_okE (e:=(2400,8)) (E:=[]) (Q:=refs2400) (Or.inl rfl) (by decide +kernel) refs2400ok
def refs2464 : List (Nat × Nat) := [(2469, 6), (2481, 6), (2528, 6), (2465, 7), (2468, 7), (2480, 7)]
theorem refs2464ok : ∀ e∈refs2464, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2464,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2469
  · exact res2481
  · exact res2528
  · exact res2465
  · exact res2468
  · exact res2480
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2464 : Imp [] 2464 8 := imp_okE (e:=(2464,8)) (E:=[]) (Q:=refs2464) (Or.inl rfl) (by decide +kernel) refs2464ok
def refs2632 : List (Nat × Nat) := [(2634, 6), (2637, 6), (2668, 6), (2636, 7), (2664, 7)]
theorem refs2632ok : ∀ e∈refs2632, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2632,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact res2634
  · exact res2637
  · exact res2668
  · exact res2636
  · exact res2664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2632 : Imp [] 2632 8 := imp_okE (e:=(2632,8)) (E:=[]) (Q:=refs2632) (Or.inl rfl) (by decide +kernel) refs2632ok
def refs2690 : List (Nat × Nat) := [(2695, 6), (2698, 6), (2706, 6), (2723, 6), (2691, 7), (2694, 7), (2722, 7)]
theorem refs2690ok : ∀ e∈refs2690, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2690,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2695
  · exact res2698
  · exact res2706
  · exact res2723
  · exact res2691
  · exact res2694
  · exact res2722
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2690 : Imp [] 2690 8 := imp_okE (e:=(2690,8)) (E:=[]) (Q:=refs2690) (Or.inl rfl) (by decide +kernel) refs2690ok
def refs2696 : List (Nat × Nat) := [(2698, 6), (2701, 6), (2713, 6), (2697, 7), (2700, 7), (2712, 7)]
theorem refs2696ok : ∀ e∈refs2696, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2696,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2698
  · exact res2701
  · exact res2713
  · exact res2697
  · exact res2700
  · exact res2712
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2696 : Imp [] 2696 8 := imp_okE (e:=(2696,8)) (E:=[]) (Q:=refs2696) (Or.inl rfl) (by decide +kernel) refs2696ok
def refs2704 : List (Nat × Nat) := [(2706, 6), (2709, 6), (2713, 6), (2736, 6), (2705, 7), (2708, 7), (2712, 7)]
theorem refs2704ok : ∀ e∈refs2704, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2704,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2706
  · exact res2709
  · exact res2713
  · exact res2736
  · exact res2705
  · exact res2708
  · exact res2712
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2704 : Imp [] 2704 8 := imp_okE (e:=(2704,8)) (E:=[]) (Q:=refs2704) (Or.inl rfl) (by decide +kernel) refs2704ok
def refs2720 : List (Nat × Nat) := [(2723, 6), (2725, 6), (2736, 6), (2721, 7), (2722, 7), (2724, 7)]
theorem refs2720ok : ∀ e∈refs2720, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2720,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2723
  · exact res2725
  · exact res2736
  · exact res2721
  · exact res2722
  · exact res2724
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2720 : Imp [] 2720 8 := imp_okE (e:=(2720,8)) (E:=[]) (Q:=refs2720) (Or.inl rfl) (by decide +kernel) refs2720ok
def refs204 : List (Nat × Nat) := [(492, 6), (717, 6), (205, 7), (220, 7), (460, 7), (716, 7), (1228, 7), (2252, 7)]
theorem refs204ok : ∀ e∈refs204, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs204,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res492
  · exact res717
  · exact res205
  · exact res220
  · exact res460
  · exact res716
  · exact res1228
  · exact res2252
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res204 : Imp [] 204 9 := imp_okE (e:=(204,9)) (E:=[]) (Q:=refs204) (Or.inl rfl) (by decide +kernel) refs204ok
def refs209 : List (Nat × Nat) := [(497, 6), (725, 6), (729, 6), (1241, 6), (217, 7), (241, 7), (465, 7), (721, 7)]
theorem refs209ok : ∀ e∈refs209, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs209,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res497
  · exact res725
  · exact res729
  · exact res1241
  · exact res217
  · exact res241
  · exact res465
  · exact res721
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res209 : Imp [] 209 9 := imp_okE (e:=(209,9)) (E:=[]) (Q:=refs209) (Or.inl rfl) (by decide +kernel) refs209ok
def refs210 : List (Nat × Nat) := [(498, 6), (730, 6), (754, 6), (218, 7), (242, 7), (466, 7), (722, 7), (1234, 7)]
theorem refs210ok : ∀ e∈refs210, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs210,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res498
  · exact res730
  · exact res754
  · exact res218
  · exact res242
  · exact res466
  · exact res722
  · exact res1234
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res210 : Imp [] 210 9 := imp_okE (e:=(210,9)) (E:=[]) (Q:=refs210) (Or.inl rfl) (by decide +kernel) refs210ok
def refs216 : List (Nat × Nat) := [(504, 6), (217, 7), (218, 7), (220, 7), (248, 7), (472, 7), (728, 8), (1240, 8)]
theorem refs216ok : ∀ e∈refs216, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs216,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res504
  · exact res217
  · exact res218
  · exact res220
  · exact res248
  · exact res472
  · exact res728
  · exact res1240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res216 : Imp [] 216 9 := imp_okE (e:=(216,9)) (E:=[]) (Q:=refs216) (Or.inl rfl) (by decide +kernel) refs216ok
def refs232 : List (Nat × Nat) := [(492, 6), (504, 6), (233, 7), (234, 7), (248, 7), (744, 7), (1256, 7), (2280, 7)]
theorem refs232ok : ∀ e∈refs232, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs232,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res492
  · exact res504
  · exact res233
  · exact res234
  · exact res248
  · exact res744
  · exact res1256
  · exact res2280
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res232 : Imp [] 232 9 := imp_okE (e:=(232,9)) (E:=[]) (Q:=refs232) (Or.inl rfl) (by decide +kernel) refs232ok
def refs353 : List (Nat × Nat) := [(485, 6), (497, 6), (867, 6), (361, 7), (369, 7), (481, 7), (865, 7), (2401, 7)]
theorem refs353ok : ∀ e∈refs353, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs353,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res497
  · exact res867
  · exact res361
  · exact res369
  · exact res481
  · exact res865
  · exact res2401
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res353 : Imp [] 353 9 := imp_okE (e:=(353,9)) (E:=[]) (Q:=refs353) (Or.inl rfl) (by decide +kernel) refs353ok
def refs354 : List (Nat × Nat) := [(486, 6), (498, 6), (867, 6), (362, 7), (370, 7), (482, 7), (866, 7), (2402, 7)]
theorem refs354ok : ∀ e∈refs354, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs354,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res486
  · exact res498
  · exact res867
  · exact res362
  · exact res370
  · exact res482
  · exact res866
  · exact res2402
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res354 : Imp [] 354 9 := imp_okE (e:=(354,9)) (E:=[]) (Q:=refs354) (Or.inl rfl) (by decide +kernel) refs354ok
def refs360 : List (Nat × Nat) := [(492, 6), (504, 6), (361, 7), (362, 7), (364, 7), (376, 7), (872, 7), (2408, 7)]
theorem refs360ok : ∀ e∈refs360, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs360,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res492
  · exact res504
  · exact res361
  · exact res362
  · exact res364
  · exact res376
  · exact res872
  · exact res2408
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res360 : Imp [] 360 9 := imp_okE (e:=(360,9)) (E:=[]) (Q:=refs360) (Or.inl rfl) (by decide +kernel) refs360ok
def refs420 : List (Nat × Nat) := [(485, 6), (486, 6), (492, 6), (934, 6), (2469, 6), (484, 7), (932, 7), (2468, 7)]
theorem refs420ok : ∀ e∈refs420, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs420,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res486
  · exact res492
  · exact res934
  · exact res2469
  · exact res484
  · exact res932
  · exact res2468
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res420 : Imp [] 420 9 := imp_okE (e:=(420,9)) (E:=[]) (Q:=refs420) (Or.inl rfl) (by decide +kernel) refs420ok
def refs432 : List (Nat × Nat) := [(497, 6), (498, 6), (504, 6), (946, 6), (2481, 6), (496, 7), (944, 7), (2480, 7)]
theorem refs432ok : ∀ e∈refs432, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs432,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res497
  · exact res498
  · exact res504
  · exact res946
  · exact res2481
  · exact res496
  · exact res944
  · exact res2480
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res432 : Imp [] 432 9 := imp_okE (e:=(432,9)) (E:=[]) (Q:=refs432) (Or.inl rfl) (by decide +kernel) refs432ok
def refs652 : List (Nat × Nat) := [(717, 6), (732, 6), (748, 6), (1692, 6), (2701, 6), (716, 7), (1676, 7), (2700, 7)]
theorem refs652ok : ∀ e∈refs652, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs652,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res717
  · exact res732
  · exact res748
  · exact res1692
  · exact res2701
  · exact res716
  · exact res1676
  · exact res2700
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res652 : Imp [] 652 9 := imp_okE (e:=(652,9)) (E:=[]) (Q:=refs652) (Or.inl rfl) (by decide +kernel) refs652ok
def refs658 : List (Nat × Nat) := [(730, 6), (754, 6), (946, 6), (666, 7), (690, 7), (722, 7), (914, 7), (1682, 7)]
theorem refs658ok : ∀ e∈refs658, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs658,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res730
  · exact res754
  · exact res946
  · exact res666
  · exact res690
  · exact res722
  · exact res914
  · exact res1682
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res658 : Imp [] 658 9 := imp_okE (e:=(658,9)) (E:=[]) (Q:=refs658) (Or.inl rfl) (by decide +kernel) refs658ok
def refs664 : List (Nat × Nat) := [(729, 6), (730, 6), (732, 6), (666, 7), (696, 7), (1688, 7), (2712, 7), (728, 8)]
theorem refs664ok : ∀ e∈refs664, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs664,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res729
  · exact res730
  · exact res732
  · exact res666
  · exact res696
  · exact res1688
  · exact res2712
  · exact res728
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res664 : Imp [] 664 9 := imp_okE (e:=(664,9)) (E:=[]) (Q:=refs664) (Or.inl rfl) (by decide +kernel) refs664ok
def refs674 : List (Nat × Nat) := [(739, 6), (742, 6), (746, 6), (682, 7), (690, 7), (930, 7), (2722, 7), (738, 8)]
theorem refs674ok : ∀ e∈refs674, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs674,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res739
  · exact res742
  · exact res746
  · exact res682
  · exact res690
  · exact res930
  · exact res2722
  · exact res738
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res674 : Imp [] 674 9 := imp_okE (e:=(674,9)) (E:=[]) (Q:=refs674) (Or.inl rfl) (by decide +kernel) refs674ok
def refs676 : List (Nat × Nat) := [(741, 6), (742, 6), (748, 6), (934, 6), (2725, 6), (740, 7), (932, 7), (2724, 7)]
theorem refs676ok : ∀ e∈refs676, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs676,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res741
  · exact res742
  · exact res748
  · exact res934
  · exact res2725
  · exact res740
  · exact res932
  · exact res2724
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res676 : Imp [] 676 9 := imp_okE (e:=(676,9)) (E:=[]) (Q:=refs676) (Or.inl rfl) (by decide +kernel) refs676ok
def refs802 : List (Nat × Nat) := [(867, 6), (874, 6), (934, 6), (810, 7), (818, 7), (866, 7), (930, 7), (2850, 7)]
theorem refs802ok : ∀ e∈refs802, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs802,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res867
  · exact res874
  · exact res934
  · exact res810
  · exact res818
  · exact res866
  · exact res930
  · exact res2850
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res802 : Imp [] 802 9 := imp_okE (e:=(802,9)) (E:=[]) (Q:=refs802) (Or.inl rfl) (by decide +kernel) refs802ok
def refs1176 : List (Nat × Nat) := [(1241, 6), (1242, 6), (1244, 6), (1180, 7), (1208, 7), (1688, 7), (3224, 7), (1240, 8)]
theorem refs1176ok : ∀ e∈refs1176, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1241
  · exact res1242
  · exact res1244
  · exact res1180
  · exact res1208
  · exact res1688
  · exact res3224
  · exact res1240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1176 : Imp [] 1176 9 := imp_okE (e:=(1176,9)) (E:=[]) (Q:=refs1176) (Or.inl rfl) (by decide +kernel) refs1176ok
def refs1224 : List (Nat × Nat) := [(1241, 6), (1242, 6), (1244, 6), (1225, 7), (1226, 7), (1228, 7), (1256, 7), (1240, 8)]
theorem refs1224ok : ∀ e∈refs1224, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1224,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1241
  · exact res1242
  · exact res1244
  · exact res1225
  · exact res1226
  · exact res1228
  · exact res1256
  · exact res1240
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1224 : Imp [] 1224 9 := imp_okE (e:=(1224,9)) (E:=[]) (Q:=refs1224) (Or.inl rfl) (by decide +kernel) refs1224ok
def refs2122 : List (Nat × Nat) := [(2123, 6), (2126, 6), (2138, 6), (2154, 6), (2250, 6), (2378, 6), (2634, 6), (3146, 6)]
theorem refs2122ok : ∀ e∈refs2122, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2122,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2123
  · exact res2126
  · exact res2138
  · exact res2154
  · exact res2250
  · exact res2378
  · exact res2634
  · exact res3146
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2122 : Imp [] 2122 9 := imp_okE (e:=(2122,9)) (E:=[]) (Q:=refs2122) (Or.inl rfl) (by decide +kernel) refs2122ok
def refs2337 : List (Nat × Nat) := [(2403, 6), (2409, 6), (2469, 6), (2345, 7), (2353, 7), (2401, 7), (2465, 7), (2849, 7)]
theorem refs2337ok : ∀ e∈refs2337, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2337,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2403
  · exact res2409
  · exact res2469
  · exact res2345
  · exact res2353
  · exact res2401
  · exact res2465
  · exact res2849
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2337 : Imp [] 2337 9 := imp_okE (e:=(2337,9)) (E:=[]) (Q:=refs2337) (Or.inl rfl) (by decide +kernel) refs2337ok
def refs2692 : List (Nat × Nat) := [(2695, 6), (2701, 6), (2709, 6), (2694, 7), (2700, 7), (2708, 7), (2724, 7), (2693, 8)]
theorem refs2692ok : ∀ e∈refs2692, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2692,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2695
  · exact res2701
  · exact res2709
  · exact res2694
  · exact res2700
  · exact res2708
  · exact res2724
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2692 : Imp [] 2692 9 := imp_okE (e:=(2692,9)) (E:=[]) (Q:=refs2692) (Or.inl rfl) (by decide +kernel) refs2692ok
def refs137 : List (Nat × Nat) := [(205, 7), (217, 7), (233, 7), (713, 7), (1225, 7), (2189, 7), (2201, 7), (2217, 7), (2249, 7), (153, 8), (201, 8), (2185, 8)]
theorem refs137ok : ∀ e∈refs137, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs137,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res217
  · exact res233
  · exact res713
  · exact res1225
  · exact res2189
  · exact res2201
  · exact res2217
  · exact res2249
  · exact res153
  · exact res201
  · exact res2185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res137 : Imp [] 137 9 := imp_okE (e:=(137,9)) (E:=[]) (Q:=refs137) (Or.inl rfl) (by decide +kernel) refs137ok
def refs896 : List (Nat × Nat) := [(906, 6), (934, 6), (946, 6), (902, 7), (914, 7), (930, 7), (932, 7), (944, 7), (898, 8), (900, 8), (912, 8), (928, 8)]
theorem refs896ok : ∀ e∈refs896, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs896,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res906
  · exact res934
  · exact res946
  · exact res902
  · exact res914
  · exact res930
  · exact res932
  · exact res944
  · exact res898
  · exact res900
  · exact res912
  · exact res928
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res896 : Imp [] 896 9 := imp_okE (e:=(896,9)) (E:=[]) (Q:=refs896) (Or.inl rfl) (by decide +kernel) refs896ok
def refs1664 : List (Nat × Nat) := [(1690, 6), (1692, 6), (1712, 6), (1674, 7), (1676, 7), (1682, 7), (1684, 7), (1688, 7), (1666, 8), (1668, 8), (1672, 8), (1680, 8)]
theorem refs1664ok : ∀ e∈refs1664, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1664,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1690
  · exact res1692
  · exact res1712
  · exact res1674
  · exact res1676
  · exact res1682
  · exact res1684
  · exact res1688
  · exact res1666
  · exact res1668
  · exact res1672
  · exact res1680
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1664 : Imp [] 1664 9 := imp_okE (e:=(1664,9)) (E:=[]) (Q:=refs1664) (Or.inl rfl) (by decide +kernel) refs1664ok
def refs2184 : List (Nat × Nat) := [(2189, 7), (2201, 7), (2217, 7), (2249, 7), (2252, 7), (2280, 7), (2185, 8), (2188, 8), (2200, 8), (2216, 8), (2248, 8), (2696, 8)]
theorem refs2184ok : ∀ e∈refs2184, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2184,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2189
  · exact res2201
  · exact res2217
  · exact res2249
  · exact res2252
  · exact res2280
  · exact res2185
  · exact res2188
  · exact res2200
  · exact res2216
  · exact res2248
  · exact res2696
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2184 : Imp [] 2184 9 := imp_okE (e:=(2184,9)) (E:=[]) (Q:=refs2184) (Or.inl rfl) (by decide +kernel) refs2184ok
def refs74 : List (Nat × Nat) := [(218, 7), (234, 7), (362, 7), (618, 7), (714, 7), (1114, 7), (90, 8), (106, 8), (202, 8), (330, 8), (1098, 8), (2122, 9)]
theorem refs74ok : ∀ e∈refs74, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs74,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res218
  · exact res234
  · exact res362
  · exact res618
  · exact res714
  · exact res1114
  · exact res90
  · exact res106
  · exact res202
  · exact res330
  · exact res1098
  · exact res2122
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res74 : Imp [] 74 10 := imp_okE (e:=(74,10)) (E:=[]) (Q:=refs74) (Or.inl rfl) (by decide +kernel) refs74ok
def refs76 : List (Nat × Nat) := [(205, 7), (220, 7), (364, 7), (460, 7), (589, 7), (604, 7), (620, 7), (92, 8), (332, 8), (588, 8), (2124, 8), (204, 9)]
theorem refs76ok : ∀ e∈refs76, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs76,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res220
  · exact res364
  · exact res460
  · exact res589
  · exact res604
  · exact res620
  · exact res92
  · exact res332
  · exact res588
  · exact res2124
  · exact res204
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res76 : Imp [] 76 10 := imp_okE (e:=(76,10)) (E:=[]) (Q:=refs76) (Or.inl rfl) (by decide +kernel) refs76ok
def refs88 : List (Nat × Nat) := [(217, 7), (218, 7), (220, 7), (248, 7), (376, 7), (90, 8), (92, 8), (120, 8), (728, 8), (1240, 8), (2136, 8), (216, 9)]
theorem refs88ok : ∀ e∈refs88, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs88,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res217
  · exact res218
  · exact res220
  · exact res248
  · exact res376
  · exact res90
  · exact res92
  · exact res120
  · exact res728
  · exact res1240
  · exact res2136
  · exact res216
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res88 : Imp [] 88 10 := imp_okE (e:=(88,10)) (E:=[]) (Q:=refs88) (Or.inl rfl) (by decide +kernel) refs88ok
def refs104 : List (Nat × Nat) := [(233, 7), (234, 7), (248, 7), (361, 7), (362, 7), (106, 8), (120, 8), (616, 8), (1128, 8), (2152, 8), (232, 9), (360, 9)]
theorem refs104ok : ∀ e∈refs104, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs104,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res233
  · exact res234
  · exact res248
  · exact res361
  · exact res362
  · exact res106
  · exact res120
  · exact res616
  · exact res1128
  · exact res2152
  · exact res232
  · exact res360
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res104 : Imp [] 104 10 := imp_okE (e:=(104,10)) (E:=[]) (Q:=refs104) (Or.inl rfl) (by decide +kernel) refs104ok
def refs140 : List (Nat × Nat) := [(205, 7), (220, 7), (460, 7), (716, 7), (1180, 7), (1228, 7), (1676, 7), (2189, 7), (1164, 8), (2188, 8), (204, 9), (652, 9)]
theorem refs140ok : ∀ e∈refs140, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs140,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res220
  · exact res460
  · exact res716
  · exact res1180
  · exact res1228
  · exact res1676
  · exact res2189
  · exact res1164
  · exact res2188
  · exact res204
  · exact res652
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res140 : Imp [] 140 10 := imp_okE (e:=(140,10)) (E:=[]) (Q:=refs140) (Or.inl rfl) (by decide +kernel) refs140ok
def refs152 : List (Nat × Nat) := [(217, 7), (218, 7), (220, 7), (248, 7), (153, 8), (184, 8), (728, 8), (1240, 8), (2200, 8), (216, 9), (664, 9), (1176, 9)]
theorem refs152ok : ∀ e∈refs152, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs152,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res217
  · exact res218
  · exact res220
  · exact res248
  · exact res153
  · exact res184
  · exact res728
  · exact res1240
  · exact res2200
  · exact res216
  · exact res664
  · exact res1176
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res152 : Imp [] 152 10 := imp_okE (e:=(152,10)) (E:=[]) (Q:=refs152) (Or.inl rfl) (by decide +kernel) refs152ok
def refs168 : List (Nat × Nat) := [(233, 7), (234, 7), (248, 7), (682, 7), (696, 7), (744, 7), (1208, 7), (1256, 7), (184, 8), (680, 8), (2216, 8), (232, 9)]
theorem refs168ok : ∀ e∈refs168, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs168,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res233
  · exact res234
  · exact res248
  · exact res682
  · exact res696
  · exact res744
  · exact res1208
  · exact res1256
  · exact res184
  · exact res680
  · exact res2216
  · exact res232
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res168 : Imp [] 168 10 := imp_okE (e:=(168,10)) (E:=[]) (Q:=refs168) (Or.inl rfl) (by decide +kernel) refs168ok
def refs292 : List (Nat × Nat) := [(485, 6), (364, 7), (484, 7), (812, 7), (932, 7), (2348, 7), (2468, 7), (300, 8), (356, 8), (804, 8), (2340, 8), (420, 9)]
theorem refs292ok : ∀ e∈refs292, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs292,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res364
  · exact res484
  · exact res812
  · exact res932
  · exact res2348
  · exact res2468
  · exact res300
  · exact res356
  · exact res804
  · exact res2340
  · exact res420
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res292 : Imp [] 292 10 := imp_okE (e:=(292,10)) (E:=[]) (Q:=refs292) (Or.inl rfl) (by decide +kernel) refs292ok
def refs296 : List (Nat × Nat) := [(361, 7), (362, 7), (364, 7), (376, 7), (810, 7), (812, 7), (872, 7), (2345, 7), (300, 8), (808, 8), (2344, 8), (360, 9)]
theorem refs296ok : ∀ e∈refs296, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs296,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res361
  · exact res362
  · exact res364
  · exact res376
  · exact res810
  · exact res812
  · exact res872
  · exact res2345
  · exact res300
  · exact res808
  · exact res2344
  · exact res360
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res296 : Imp [] 296 10 := imp_okE (e:=(296,10)) (E:=[]) (Q:=refs296) (Or.inl rfl) (by decide +kernel) refs296ok
def refs304 : List (Nat × Nat) := [(369, 7), (370, 7), (376, 7), (496, 7), (818, 7), (944, 7), (2353, 7), (2480, 7), (368, 8), (816, 8), (2352, 8), (432, 9)]
theorem refs304ok : ∀ e∈refs304, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs304,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res369
  · exact res370
  · exact res376
  · exact res496
  · exact res818
  · exact res944
  · exact res2353
  · exact res2480
  · exact res368
  · exact res816
  · exact res2352
  · exact res432
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res304 : Imp [] 304 10 := imp_okE (e:=(304,10)) (E:=[]) (Q:=refs304) (Or.inl rfl) (by decide +kernel) refs304ok
def refs328 : List (Nat × Nat) := [(361, 7), (362, 7), (364, 7), (376, 7), (460, 7), (472, 7), (329, 8), (330, 8), (332, 8), (840, 8), (2376, 8), (360, 9)]
theorem refs328ok : ∀ e∈refs328, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs328,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res361
  · exact res362
  · exact res364
  · exact res376
  · exact res460
  · exact res472
  · exact res329
  · exact res330
  · exact res332
  · exact res840
  · exact res2376
  · exact res360
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res328 : Imp [] 328 10 := imp_okE (e:=(328,10)) (E:=[]) (Q:=refs328) (Or.inl rfl) (by decide +kernel) refs328ok
def refs352 : List (Nat × Nat) := [(361, 7), (362, 7), (364, 7), (369, 7), (356, 8), (368, 8), (480, 8), (864, 8), (2400, 8), (353, 9), (354, 9), (360, 9)]
theorem refs352ok : ∀ e∈refs352, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs352,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res361
  · exact res362
  · exact res364
  · exact res369
  · exact res356
  · exact res368
  · exact res480
  · exact res864
  · exact res2400
  · exact res353
  · exact res354
  · exact res360
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res352 : Imp [] 352 10 := imp_okE (e:=(352,10)) (E:=[]) (Q:=refs352) (Or.inl rfl) (by decide +kernel) refs352ok
def refs416 : List (Nat × Nat) := [(481, 7), (482, 7), (484, 7), (496, 7), (930, 7), (932, 7), (944, 7), (480, 8), (928, 8), (2464, 8), (420, 9), (432, 9)]
theorem refs416ok : ∀ e∈refs416, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs416,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res481
  · exact res482
  · exact res484
  · exact res496
  · exact res930
  · exact res932
  · exact res944
  · exact res480
  · exact res928
  · exact res2464
  · exact res420
  · exact res432
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res416 : Imp [] 416 10 := imp_okE (e:=(416,10)) (E:=[]) (Q:=refs416) (Or.inl rfl) (by decide +kernel) refs416ok
def refs584 : List (Nat × Nat) := [(589, 7), (604, 7), (618, 7), (620, 7), (632, 7), (713, 7), (714, 7), (588, 8), (616, 8), (728, 8), (840, 8), (2632, 8)]
theorem refs584ok : ∀ e∈refs584, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs584,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res589
  · exact res604
  · exact res618
  · exact res620
  · exact res632
  · exact res713
  · exact res714
  · exact res588
  · exact res616
  · exact res728
  · exact res840
  · exact res2632
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res584 : Imp [] 584 10 := imp_okE (e:=(584,10)) (E:=[]) (Q:=refs584) (Or.inl rfl) (by decide +kernel) refs584ok
def refs642 : List (Nat × Nat) := [(666, 7), (682, 7), (690, 7), (707, 7), (646, 8), (650, 8), (738, 8), (898, 8), (1666, 8), (2690, 8), (658, 9), (674, 9)]
theorem refs642ok : ∀ e∈refs642, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs642,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res666
  · exact res682
  · exact res690
  · exact res707
  · exact res646
  · exact res650
  · exact res738
  · exact res898
  · exact res1666
  · exact res2690
  · exact res658
  · exact res674
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res642 : Imp [] 642 10 := imp_okE (e:=(642,10)) (E:=[]) (Q:=refs642) (Or.inl rfl) (by decide +kernel) refs642ok
def refs644 : List (Nat × Nat) := [(710, 7), (716, 7), (724, 7), (646, 8), (660, 8), (709, 8), (900, 8), (1668, 8), (2693, 8), (652, 9), (676, 9), (2692, 9)]
theorem refs644ok : ∀ e∈refs644, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs644,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res710
  · exact res716
  · exact res724
  · exact res646
  · exact res660
  · exact res709
  · exact res900
  · exact res1668
  · exact res2693
  · exact res652
  · exact res676
  · exact res2692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res644 : Imp [] 644 10 := imp_okE (e:=(644,10)) (E:=[]) (Q:=refs644) (Or.inl rfl) (by decide +kernel) refs644ok
def refs648 : List (Nat × Nat) := [(666, 7), (682, 7), (696, 7), (713, 7), (714, 7), (650, 8), (680, 8), (728, 8), (1672, 8), (2696, 8), (652, 9), (664, 9)]
theorem refs648ok : ∀ e∈refs648, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs648,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res666
  · exact res682
  · exact res696
  · exact res713
  · exact res714
  · exact res650
  · exact res680
  · exact res728
  · exact res1672
  · exact res2696
  · exact res652
  · exact res664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res648 : Imp [] 648 10 := imp_okE (e:=(648,10)) (E:=[]) (Q:=refs648) (Or.inl rfl) (by decide +kernel) refs648ok
def refs656 : List (Nat × Nat) := [(666, 7), (690, 7), (696, 7), (721, 7), (660, 8), (688, 8), (728, 8), (912, 8), (1680, 8), (2704, 8), (658, 9), (664, 9)]
theorem refs656ok : ∀ e∈refs656, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs656,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res666
  · exact res690
  · exact res696
  · exact res721
  · exact res660
  · exact res688
  · exact res728
  · exact res912
  · exact res1680
  · exact res2704
  · exact res658
  · exact res664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res656 : Imp [] 656 10 := imp_okE (e:=(656,10)) (E:=[]) (Q:=refs656) (Or.inl rfl) (by decide +kernel) refs656ok
def refs672 : List (Nat × Nat) := [(682, 7), (690, 7), (696, 7), (737, 7), (740, 7), (680, 8), (688, 8), (738, 8), (928, 8), (2720, 8), (674, 9), (676, 9)]
theorem refs672ok : ∀ e∈refs672, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs672,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res682
  · exact res690
  · exact res696
  · exact res737
  · exact res740
  · exact res680
  · exact res688
  · exact res738
  · exact res928
  · exact res2720
  · exact res674
  · exact res676
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res672 : Imp [] 672 10 := imp_okE (e:=(672,10)) (E:=[]) (Q:=refs672) (Or.inl rfl) (by decide +kernel) refs672ok
def refs704 : List (Nat × Nat) := [(707, 7), (710, 7), (713, 7), (714, 7), (716, 7), (721, 7), (722, 7), (724, 7), (737, 7), (709, 8), (728, 8), (738, 8)]
theorem refs704ok : ∀ e∈refs704, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs704,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res707
  · exact res710
  · exact res713
  · exact res714
  · exact res716
  · exact res721
  · exact res722
  · exact res724
  · exact res737
  · exact res709
  · exact res728
  · exact res738
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res704 : Imp [] 704 10 := imp_okE (e:=(704,10)) (E:=[]) (Q:=refs704) (Or.inl rfl) (by decide +kernel) refs704ok
def refs800 : List (Nat × Nat) := [(810, 7), (812, 7), (818, 7), (865, 7), (866, 7), (872, 7), (804, 8), (808, 8), (816, 8), (864, 8), (928, 8), (802, 9)]
theorem refs800ok : ∀ e∈refs800, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs800,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res810
  · exact res812
  · exact res818
  · exact res865
  · exact res866
  · exact res872
  · exact res804
  · exact res808
  · exact res816
  · exact res864
  · exact res928
  · exact res802
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res800 : Imp [] 800 10 := imp_okE (e:=(800,10)) (E:=[]) (Q:=refs800) (Or.inl rfl) (by decide +kernel) refs800ok
def refs1160 : List (Nat × Nat) := [(1180, 7), (1208, 7), (1225, 7), (1226, 7), (1228, 7), (1256, 7), (1674, 7), (1164, 8), (1240, 8), (1672, 8), (1176, 9), (1224, 9)]
theorem refs1160ok : ∀ e∈refs1160, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1160,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1180
  · exact res1208
  · exact res1225
  · exact res1226
  · exact res1228
  · exact res1256
  · exact res1674
  · exact res1164
  · exact res1240
  · exact res1672
  · exact res1176
  · exact res1224
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1160 : Imp [] 1160 10 := imp_okE (e:=(1160,10)) (E:=[]) (Q:=refs1160) (Or.inl rfl) (by decide +kernel) refs1160ok
def refs2120 : List (Nat × Nat) := [(2249, 7), (2252, 7), (2280, 7), (2380, 7), (2121, 8), (2124, 8), (2136, 8), (2152, 8), (2248, 8), (2376, 8), (2632, 8), (2122, 9)]
theorem refs2120ok : ∀ e∈refs2120, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2120,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2249
  · exact res2252
  · exact res2280
  · exact res2380
  · exact res2121
  · exact res2124
  · exact res2136
  · exact res2152
  · exact res2248
  · exact res2376
  · exact res2632
  · exact res2122
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2120 : Imp [] 2120 10 := imp_okE (e:=(2120,10)) (E:=[]) (Q:=refs2120) (Or.inl rfl) (by decide +kernel) refs2120ok
def refs2336 : List (Nat × Nat) := [(2345, 7), (2348, 7), (2353, 7), (2401, 7), (2402, 7), (2408, 7), (2340, 8), (2344, 8), (2352, 8), (2400, 8), (2464, 8), (2337, 9)]
theorem refs2336ok : ∀ e∈refs2336, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2336,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2345
  · exact res2348
  · exact res2353
  · exact res2401
  · exact res2402
  · exact res2408
  · exact res2340
  · exact res2344
  · exact res2352
  · exact res2400
  · exact res2464
  · exact res2337
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2336 : Imp [] 2336 10 := imp_okE (e:=(2336,10)) (E:=[]) (Q:=refs2336) (Or.inl rfl) (by decide +kernel) refs2336ok
def refs200 : List (Nat × Nat) := [(205, 7), (217, 7), (218, 7), (201, 8), (202, 8), (728, 8), (1240, 8), (2248, 8), (204, 9), (216, 9), (232, 9), (1224, 9)]
theorem refs200ok : ∀ e∈refs200, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs200,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res217
  · exact res218
  · exact res201
  · exact res202
  · exact res728
  · exact res1240
  · exact res2248
  · exact res204
  · exact res216
  · exact res232
  · exact res1224
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p0 : okS refs200 200 10 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p1 : okS refs200 200 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800000400000010 60) 0x18002000c0018) 60) 0x4040400000310),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p2 : okS refs200 200 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x7fffffbffffffef) 60) 0xffe7ffdfff3ffe7) 60) 0xffbfbfbfffffcef),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p3 : okS refs200 200 10 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p4 : okS refs200 200 10 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p5 : okS refs200 200 10 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p6 : okS refs200 200 10 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p7 : okS refs200 200 10 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p8 : okS refs200 200 10 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p9 : okS refs200 200 10 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p10 : okS refs200 200 10 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200_p11 : okS refs200 200 10 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res200 : Imp [] 200 11 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800000400000010 60) 0x18002000c0018) 60) 0x4040400000310),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x7fffffbffffffef) 60) 0xffe7ffdfff3ffe7) 60) 0xffbfbfbfffffcef),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1)] refs200ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800000400000010 60) 0x18002000c0018) 60) 0x4040400000310),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x7fffffbffffffef) 60) 0xffe7ffdfff3ffe7) 60) 0xffbfbfbfffffcef),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1)] : List (Nat × Nat × Nat)).all (okS refs200 200 10) = true
  simp only [List.all_cons,List.all_nil,res200_p0,res200_p1,res200_p2,res200_p3,res200_p4,res200_p5,res200_p6,res200_p7,res200_p8,res200_p9,res200_p10,res200_p11] <;> rfl
def refs208 : List (Nat × Nat) := [(217, 7), (218, 7), (220, 7), (241, 7), (242, 7), (240, 8), (464, 8), (728, 8), (1240, 8), (209, 9), (210, 9), (216, 9)]
theorem refs208ok : ∀ e∈refs208, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs208,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res217
  · exact res218
  · exact res220
  · exact res241
  · exact res242
  · exact res240
  · exact res464
  · exact res728
  · exact res1240
  · exact res209
  · exact res210
  · exact res216
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p0 : okS refs208 208 10 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p1 : okS refs208 208 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100010000040 60) 0x800000004a001b0) 60) 0x80400020000),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p2 : okS refs208 208 10 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffefffefffffbf) 60) 0x7fffffffb5ffe4f) 60) 0xffff7fbfffdffff),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p3 : okS refs208 208 10 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p4 : okS refs208 208 10 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p5 : okS refs208 208 10 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p6 : okS refs208 208 10 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p7 : okS refs208 208 10 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p8 : okS refs208 208 10 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p9 : okS refs208 208 10 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p10 : okS refs208 208 10 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208_p11 : okS refs208 208 10 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res208 : Imp [] 208 11 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100010000040 60) 0x800000004a001b0) 60) 0x80400020000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffefffefffffbf) 60) 0x7fffffffb5ffe4f) 60) 0xffff7fbfffdffff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1)] refs208ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100010000040 60) 0x800000004a001b0) 60) 0x80400020000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffefffefffffbf) 60) 0x7fffffffb5ffe4f) 60) 0xffff7fbfffdffff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1)] : List (Nat × Nat × Nat)).all (okS refs208 208 10) = true
  simp only [List.all_cons,List.all_nil,res208_p0,res208_p1,res208_p2,res208_p3,res208_p4,res208_p5,res208_p6,res208_p7,res208_p8,res208_p9,res208_p10,res208_p11] <;> rfl
def refs72 : List (Nat × Nat) := [(1224, 9), (74, 10), (76, 10), (88, 10), (104, 10), (328, 10), (584, 10), (2120, 10), (200, 11)]
theorem refs72ok : ∀ e∈refs72, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs72,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1224
  · exact res74
  · exact res76
  · exact res88
  · exact res104
  · exact res328
  · exact res584
  · exact res2120
  · exact res200
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res72 : Imp [] 72 12 := imp_okE (e:=(72,12)) (E:=[]) (Q:=refs72) (Or.inl rfl) (by decide +kernel) refs72ok
def refs136 : List (Nat × Nat) := [(153, 8), (728, 8), (1240, 8), (137, 9), (204, 9), (216, 9), (232, 9), (652, 9), (664, 9), (1176, 9), (1224, 9), (2184, 9), (140, 10), (152, 10), (168, 10), (648, 10), (1160, 10), (200, 11)]
theorem refs136ok : ∀ e∈refs136, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs136,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res153
  · exact res728
  · exact res1240
  · exact res137
  · exact res204
  · exact res216
  · exact res232
  · exact res652
  · exact res664
  · exact res1176
  · exact res1224
  · exact res2184
  · exact res140
  · exact res152
  · exact res168
  · exact res648
  · exact res1160
  · exact res200
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p0 : okS refs136 136 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p1 : okS refs136 136 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400440000000 60) 0x400000000000000) 60) 0x4000),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p2 : okS refs136 136 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x884000000000000 60) 0x9800) 60) 0x800040000800),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p3 : okS refs136 136 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x77bbffbbfffffff) 60) 0xbffffffffff67ff) 60) 0xfff7fffbfffb7ff),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p4 : okS refs136 136 11 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p5 : okS refs136 136 11 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p6 : okS refs136 136 11 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p7 : okS refs136 136 11 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p8 : okS refs136 136 11 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p9 : okS refs136 136 11 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p10 : okS refs136 136 11 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p11 : okS refs136 136 11 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p12 : okS refs136 136 11 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136_p13 : okS refs136 136 11 (11,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136 : Imp [] 136 12 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400440000000 60) 0x400000000000000) 60) 0x4000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x884000000000000 60) 0x9800) 60) 0x800040000800),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x77bbffbbfffffff) 60) 0xbffffffffff67ff) 60) 0xfff7fffbfffb7ff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] refs136ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400440000000 60) 0x400000000000000) 60) 0x4000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x884000000000000 60) 0x9800) 60) 0x800040000800),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x77bbffbbfffffff) 60) 0xbffffffffff67ff) 60) 0xfff7fffbfffb7ff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] : List (Nat × Nat × Nat)).all (okS refs136 136 11) = true
  simp only [List.all_cons,List.all_nil,res136_p0,res136_p1,res136_p2,res136_p3,res136_p4,res136_p5,res136_p6,res136_p7,res136_p8,res136_p9,res136_p10,res136_p11,res136_p12,res136_p13] <;> rfl
def refs192 : List (Nat × Nat) := [(200, 11), (208, 11)]
theorem refs192ok : ∀ e∈refs192, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs192,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res200
  · exact res208
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res192 : Imp [] 192 12 := imp_okE (e:=(192,12)) (E:=[]) (Q:=refs192) (Or.inl rfl) (by decide +kernel) refs192ok
def refs288 : List (Nat × Nat) := [(300, 8), (356, 8), (368, 8), (480, 8), (353, 9), (354, 9), (360, 9), (420, 9), (432, 9), (802, 9), (2337, 9), (292, 10), (296, 10), (304, 10), (352, 10), (416, 10), (800, 10), (2336, 10)]
theorem refs288ok : ∀ e∈refs288, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs288,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res300
  · exact res356
  · exact res368
  · exact res480
  · exact res353
  · exact res354
  · exact res360
  · exact res420
  · exact res432
  · exact res802
  · exact res2337
  · exact res292
  · exact res296
  · exact res304
  · exact res352
  · exact res416
  · exact res800
  · exact res2336
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p0 : okS refs288 288 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p1 : okS refs288 288 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x400000000030000) 60) 0x91000001),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p2 : okS refs288 288 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffffffffb) 60) 0xbfffffffffcffff) 60) 0xfffffff6efffffe),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p3 : okS refs288 288 11 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p4 : okS refs288 288 11 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p5 : okS refs288 288 11 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p6 : okS refs288 288 11 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p7 : okS refs288 288 11 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p8 : okS refs288 288 11 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p9 : okS refs288 288 11 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p10 : okS refs288 288 11 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p11 : okS refs288 288 11 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288_p12 : okS refs288 288 11 (11,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288 : Imp [] 288 12 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x400000000030000) 60) 0x91000001),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffffffffb) 60) 0xbfffffffffcffff) 60) 0xfffffff6efffffe),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] refs288ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x400000000030000) 60) 0x91000001),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffffffffb) 60) 0xbfffffffffcffff) 60) 0xfffffff6efffffe),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] : List (Nat × Nat × Nat)).all (okS refs288 288 11) = true
  simp only [List.all_cons,List.all_nil,res288_p0,res288_p1,res288_p2,res288_p3,res288_p4,res288_p5,res288_p6,res288_p7,res288_p8,res288_p9,res288_p10,res288_p11,res288_p12] <;> rfl
def refs640 : List (Nat × Nat) := [(709, 8), (728, 8), (738, 8), (2693, 8), (652, 9), (658, 9), (664, 9), (674, 9), (676, 9), (896, 9), (1664, 9), (2692, 9), (642, 10), (644, 10), (648, 10), (656, 10), (672, 10), (704, 10)]
theorem refs640ok : ∀ e∈refs640, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs640,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res709
  · exact res728
  · exact res738
  · exact res2693
  · exact res652
  · exact res658
  · exact res664
  · exact res674
  · exact res676
  · exact res896
  · exact res1664
  · exact res2692
  · exact res642
  · exact res644
  · exact res648
  · exact res656
  · exact res672
  · exact res704
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p0 : okS refs640 640 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p1 : okS refs640 640 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2080088018010 60) 0x200000001040000) 60) 0x80010018008000),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p2 : okS refs640 640 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffdf7ff77fe7fef) 60) 0xdfffffffefbffff) 60) 0xf7ffeffe7ff7fff),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p3 : okS refs640 640 11 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p4 : okS refs640 640 11 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p5 : okS refs640 640 11 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p6 : okS refs640 640 11 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p7 : okS refs640 640 11 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p8 : okS refs640 640 11 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p9 : okS refs640 640 11 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p10 : okS refs640 640 11 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p11 : okS refs640 640 11 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640_p12 : okS refs640 640 11 (11,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640 : Imp [] 640 12 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2080088018010 60) 0x200000001040000) 60) 0x80010018008000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffdf7ff77fe7fef) 60) 0xdfffffffefbffff) 60) 0xf7ffeffe7ff7fff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] refs640ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2080088018010 60) 0x200000001040000) 60) 0x80010018008000),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffdf7ff77fe7fef) 60) 0xdfffffffefbffff) 60) 0xf7ffeffe7ff7fff),0),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)] : List (Nat × Nat × Nat)).all (okS refs640 640 11) = true
  simp only [List.all_cons,List.all_nil,res640_p0,res640_p1,res640_p2,res640_p3,res640_p4,res640_p5,res640_p6,res640_p7,res640_p8,res640_p9,res640_p10,res640_p11,res640_p12] <;> rfl
def refs8 : List (Nat × Nat) := [(72, 12), (136, 12)]
theorem refs8ok : ∀ e∈refs8, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res72
  · exact res136
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res8 : Imp [] 8 13 := imp_okE (e:=(8,13)) (E:=[]) (Q:=refs8) (Or.inl rfl) (by decide +kernel) refs8ok
def refs128 : List (Nat × Nat) := [(192, 12), (640, 12)]
theorem refs128ok : ∀ e∈refs128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res192
  · exact res640
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128 : Imp [] 128 13 := imp_okE (e:=(128,13)) (E:=[]) (Q:=refs128) (Or.inl rfl) (by decide +kernel) refs128ok
def refs0 : List (Nat × Nat) := [(288, 12), (8, 13), (128, 13)]
theorem refs0ok : ∀ e∈refs0, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact res288
  · exact res8
  · exact res128
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p0 : okS refs0 0 13 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p1 : okS refs0 0 13 (1,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p2 : okS refs0 0 13 (2,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p3 : okS refs0 0 13 (3,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p4 : okS refs0 0 13 (4,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p5 : okS refs0 0 13 (5,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p6 : okS refs0 0 13 (6,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p7 : okS refs0 0 13 (7,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p8 : okS refs0 0 13 (8,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p9 : okS refs0 0 13 (9,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p10 : okS refs0 0 13 (10,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p11 : okS refs0 0 13 (11,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p12 : okS refs0 0 13 (12,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0_p13 : okS refs0 0 13 (13,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0 : Imp [] 0 14 := by
  apply imp_run [(0,FF,1),(1,FF,1),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1),(12,FF,1),(13,FF,1)] refs0ok (by decide +kernel)
  change ([(0,FF,1),(1,FF,1),(2,FF,1),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1),(12,FF,1),(13,FF,1)] : List (Nat × Nat × Nat)).all (okS refs0 0 13) = true
  simp only [List.all_cons,List.all_nil,res0_p0,res0_p1,res0_p2,res0_p3,res0_p4,res0_p5,res0_p6,res0_p7,res0_p8,res0_p9,res0_p10,res0_p11,res0_p12,res0_p13] <;> rfl
end PEqualNP.Outside.L_meta_136026_aux
open PEqualNP.Outside.L_meta_136026_aux in
theorem PEqualNP.Outside.L_meta_136026 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  intro D fan _ right
  by_contra hlt
  have hnot : PEqualNP.NotBracket.notCount D ≤ UNOT := by
    rw [← ncL_eq]
    change (D.gates.filter _).length ≤ 16
    have hlen : D.gates.length = D.size := rfl
    exact le_trans (List.length_filter_le _ _) (by omega)
  exact res0 D.size (by omega) (onRows D fan hnot right)
