import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124710__k13_aux


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 2728398277

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (2728398277 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨704,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨2883584,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨262209,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨524418,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩,⟨2097672,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 2884299 2097345 786954 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 2884299 2097345 786954 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5) = true := by decide +kernel
lemma sub_0 : SubRefute 2884299 5 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨14,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨896,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨3670016,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨524418,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨1048836,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩,⟨2097672,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 3670926 2097540 1573386 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 3670926 2097540 1573386 0xfffff 0 0 5 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 5) = true := by decide +kernel
lemma sub_1 : SubRefute 3670926 5 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨1600,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨6553600,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨262209,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨2097672,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨4195344,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 6555225 2098241 4456984 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 6555225 2098241 4456984 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5) = true := by decide +kernel
lemma sub_2 : SubRefute 6555225 5 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨28,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨1792,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨7340032,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1048836,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨2097672,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨4195344,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 7341852 2098436 5243416 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 7341852 2098436 5243416 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 7341852 5 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨41,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨2624,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨10747904,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨262209,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨2097672,0xf000,0x55555,0xa000,0x5a555,0,0,0⟩,⟨8390688,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 10750569 10487873 262696 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 10750569 10487873 262696 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 10750569 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨42,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨2688,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨11010048,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨524418,0x1f,0x8c631,0xe,0x8c62e,0,0,0⟩,⟨2097672,0x7c00,0x5294a,0x5400,0x5554a,0,0,0⟩,⟨8390688,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 11012778 10487936 524842 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 11012778 10487936 524842 0xfffff 0 0 4 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 4) = true := by decide +kernel
lemma sub_5 : SubRefute 11012778 4 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨2688,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨172032,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨11010048,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨532608,0x1f,0x94a52,0xd,0x94a4d,0,0,0⟩,⟨2130432,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨8521728,0xf83e0,0x42108,0xb82e0,0xba2e8,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 11184768 10487936 696832 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 11184768 10487936 696832 0xfffff 0 0 4 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 4) = true := by decide +kernel
lemma sub_6 : SubRefute 11184768 4 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨44,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨2816,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨11534336,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1048836,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨2097672,0xf000,0x55555,0xa000,0x5a555,0,0,0⟩,⟨8390688,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 11537196 10488068 1049128 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 11537196 10488068 1049128 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 11537196 5 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨56,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨3584,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨14680064,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2097672,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨4195344,0x1f,0x94a52,0xd,0x94a4d,0,0,0⟩,⟨8390688,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 14683704 10488832 4194872 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 14683704 10488832 4194872 0xfffff 0 0 4 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 4) = true := by decide +kernel
lemma sub_8 : SubRefute 14683704 4 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := [⟨3584,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨229376,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨14680064,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2130432,0x7c00,0x18c63,0x7000,0x1f063,0,0,0⟩,⟨4260864,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨8521728,0xf83e0,0x42108,0xb82e0,0xba2e8,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 14913024 10488832 4424192 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 14913024 10488832 4424192 0xfffff 0 0 4 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 4) = true := by decide +kernel
lemma sub_9 : SubRefute 14913024 4 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨704,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2883584,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨184549376,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039424,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨34078848,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩,⟨136315392,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 187433664 35651776 151781888 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 187433664 35651776 151781888 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 187433664 5 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := [⟨896,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨3670016,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨234881024,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨34078848,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨68157696,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨136315392,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 238551936 35651968 202899968 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 238551936 35651968 202899968 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5) = true := by decide +kernel
lemma sub_11 : SubRefute 238551936 5 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := [⟨1664,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨6815744,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨436207616,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨34078848,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨136315392,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨272630784,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 443025024 35652736 407372288 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 443025024 35652736 407372288 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 443025024 5 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨35,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨9175040,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨587202560,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨17039361,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨34078722,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨545259552,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 596377635 578813953 17563682 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 596377635 578813953 17563682 0xfffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 596377635 5 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨38,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨9961472,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨637534208,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨34078722,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨68157444,0x1f,0xc6318,0x7,0xc6307,0,0,0⟩,⟨545259552,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 647495718 578813956 68681762 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 647495718 578813956 68681762 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 647495718 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨704,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2883584,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨11811160064,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1074004032,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨2148008064,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩,⟨8592032256,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 11814044352 2149580992 9664463360 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 11814044352 2149580992 9664463360 0xfffff 0 0 5 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 11814044352 5 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨896,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨3670016,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨15032385536,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2148008064,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨4296016128,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨8592032256,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 15036056448 2149581184 12886475264 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 15036056448 2149581184 12886475264 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 15036056448 5 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨1664,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨6815744,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2148008064,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨8592032256,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨17184064512,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 27924104832 2149581952 25774522880 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 27924104832 2149581952 25774522880 0xfffff 0 0 5 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5) = true := by decide +kernel
lemma sub_17 : SubRefute 27924104832 5 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := [⟨35,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨587202560,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨37580963840,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1090519041,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨2181038082,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨34896609312,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 38168166435 2717908993 35450257442 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 38168166435 2717908993 35450257442 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5) = true := by decide +kernel
lemma sub_18 : SubRefute 38168166435 5 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨38,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨637534208,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨40802189312,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181038082,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨4362076164,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨34896609312,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 41439723558 2717908996 38721814562 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 41439723558 2717908996 38721814562 0xfffff 0 0 5 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5) = true := by decide +kernel
lemma sub_19 : SubRefute 41439723558 5 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨2688,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨11010048,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨45097156608,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨2148008064,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨8592032256,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨34368129024,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 45108169344 2157971584 42950197760 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 45108169344 2157971584 42950197760 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 45108169344 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨11010048,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨704643072,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨45097156608,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨2181562368,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨8726249472,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨34904997888,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 45812809728 2728394752 43084414976 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 45812809728 2728394752 43084414976 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 45812809728 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨13107200,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨838860800,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨53687091200,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181562368,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨17452498944,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨34904997888,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 54539059200 2726297600 51812761600 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 54539059200 2726297600 51812761600 0xfffff 0 0 4 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 4) = true := by decide +kernel
lemma sub_22 : SubRefute 54539059200 4 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨3584,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨14680064,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩,⟨60129542144,0x0,0xe739c,0x0,0xe739c,0,0,0⟩,⟨8592032256,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨17184064512,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨34368129024,0xf83e0,0x84210,0x781e0,0x7c1f0,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 60144225792 10488832 60133736960 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 60144225792 10488832 60133736960 0xfffff 0 0 4 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 4) = true := by decide +kernel
lemma sub_23 : SubRefute 60144225792 4 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := [⟨41,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2624,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨167936,0x0,0x3870e1c38,0x0,0x3870e1c38,1,0,1⟩,⟨10747904,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨266305,0x3fff,0x489122448,0x1bb7,0x489121bb7,0,0,0⟩,⟨2130440,0xfe00000,0x152a54a95,0xd400000,0x15d454a95,0,0,0⟩,⟨8521760,0x7f01fc000,0x224489122,0x5d0174000,0x5d4575122,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 10918505 10487873 430632 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 10918505 10487873 430632 0x7ffffffff 32 32 6 [(10750569,6)] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 6) = true := by decide +kernel
lemma sub_24 : SubRefute 10918505 6 :=
  prove_submat chk_24 (ball_cons sub_4 (ball_nil)) ok_24
def inpw_25 : List W := [⟨43,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨2752,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨11272192,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨262209,0xfff,0x410410410,0xbef,0x410410bef,0,0,0⟩,⟨524418,0x3f000,0x861861861,0x1e000,0x86185e861,0,0,0⟩,⟨2097672,0x3f000000,0x28a28a28a,0x35000000,0x2b528a28a,0,0,0⟩,⟨8390688,0xfc0fc0000,0x104104104,0xec0ec0000,0xec4ec4104,1,0,1⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 11274987 10488001 786986 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 11274987 10488001 786986 0xfffffffff 32 32 6 [(2884299,6)] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 6) = true := by decide +kernel
lemma sub_25 : SubRefute 11274987 6 :=
  prove_submat chk_25 (ball_cons sub_0 (ball_nil)) ok_25
def inpw_26 : List W := [⟨44,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2816,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨180224,0x0,0x3870e1c38,0x0,0x3870e1c38,1,0,1⟩,⟨11534336,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨1065220,0x3fff,0x489122448,0x1bb7,0x489121bb7,0,0,0⟩,⟨2130440,0xfe00000,0x152a54a95,0xd400000,0x15d454a95,0,0,0⟩,⟨8521760,0x7f01fc000,0x224489122,0x5d0174000,0x5d4575122,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 11717420 10488068 1229352 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 11717420 10488068 1229352 0x7ffffffff 32 32 6 [(11537196,6)] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 6) = true := by decide +kernel
lemma sub_26 : SubRefute 11717420 6 :=
  prove_submat chk_26 (ball_cons sub_7 (ball_nil)) ok_26
def inpw_27 : List W := [⟨45,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨2880,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨11796480,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨262209,0x7c1f,0x210842108,0x5c17,0x210845d17,0,0,0⟩,⟨1048836,0xf83e0,0x421084210,0x781e0,0x42107c1f0,1,0,1⟩,⟨2097672,0x3e000000,0x14a5294a5,0x34000000,0x1745294a5,0,0,0⟩,⟨8390688,0x7c1f00000,0x84210842,0x741d00000,0x745d10842,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 11799405 10488133 1311272 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 11799405 10488133 1311272 0x7ffffffff 32 32 6 [(10750569,6)] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 6) = true := by decide +kernel
lemma sub_27 : SubRefute 11799405 6 :=
  prove_submat chk_27 (ball_cons sub_4 (ball_nil)) ok_27
def inpw_28 : List W := [⟨46,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨2944,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨12058624,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨524418,0xfc0,0x451451451,0xb80,0x451451b91,0,0,0⟩,⟨1048836,0x3f03f,0x820820820,0x1f01f,0x82081f81f,0,0,0⟩,⟨2097672,0x3f000000,0x28a28a28a,0x35000000,0x2b528a28a,0,0,0⟩,⟨8390688,0xfc0fc0000,0x104104104,0xec0ec0000,0xec4ec4104,1,0,1⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 12061614 10488196 1573418 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 12061614 10488196 1573418 0xfffffffff 32 32 6 [(3670926,6)] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 6) = true := by decide +kernel
lemma sub_28 : SubRefute 12061614 6 :=
  prove_submat chk_28 (ball_cons sub_1 (ball_nil)) ok_28
def inpw_29 : List W := [⟨57,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨3648,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨14942208,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨262209,0xfff,0x410410410,0xbef,0x410410bef,0,0,0⟩,⟨2097672,0x3f000000,0x249249249,0x36000000,0x276249249,0,0,0⟩,⟨4195344,0x3f000,0x8a28a28a2,0x1d000,0x8a289d8a2,0,0,0⟩,⟨8390688,0xfc0fc0000,0x104104104,0xec0ec0000,0xec4ec4104,1,0,1⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 14945913 10488897 4457016 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 14945913 10488897 4457016 0xfffffffff 32 32 6 [(6555225,6)] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 6) = true := by decide +kernel
lemma sub_29 : SubRefute 14945913 6 :=
  prove_submat chk_29 (ball_cons sub_2 (ball_nil)) ok_29
def inpw_30 : List W := [⟨60,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨3840,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨15728640,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1048836,0xfff,0x410410410,0xbef,0x410410bef,0,0,0⟩,⟨2097672,0x3f000000,0x249249249,0x36000000,0x276249249,0,0,0⟩,⟨4195344,0x3f000,0x8a28a28a2,0x1d000,0x8a289d8a2,0,0,0⟩,⟨8390688,0xfc0fc0000,0x104104104,0xec0ec0000,0xec4ec4104,1,0,1⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 15732540 10489092 5243448 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 15732540 10489092 5243448 0xfffffffff 32 32 6 [(7341852,6)] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 6) = true := by decide +kernel
lemma sub_30 : SubRefute 15732540 6 :=
  prove_submat chk_30 (ball_cons sub_3 (ball_nil)) ok_30
def inpw_31 : List W := [⟨11,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨704,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨2883584,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨184549376,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨17039425,0x3fff,0x2850a1428,0x2bd7,0x2850a2bd7,0,0,0⟩,⟨34078850,0x7f01fc000,0x112244891,0x6e01b8000,0x6e23b8891,0,0,0⟩,⟨136315400,0xfe00000,0x468d1a346,0x7200000,0x46731a346,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 187433675 35651777 151781898 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 187433675 35651777 151781898 0x7ffffffff 32 32 6 [(2884299,6)] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 6) = true := by decide +kernel
lemma sub_31 : SubRefute 187433675 6 :=
  prove_submat chk_31 (ball_cons sub_0 (ball_nil)) ok_31
def inpw_32 : List W := [⟨14,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨896,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨3670016,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨234881024,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨34078850,0x7f0003f80,0x91224489,0x760003b00,0x761227b09,0,0,0⟩,⟨68157700,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨136315400,0xfe00000,0x468d1a346,0x7200000,0x46731a346,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 238551950 35651972 202899978 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 238551950 35651972 202899978 0x7ffffffff 32 32 6 [(3670926,6)] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 6) = true := by decide +kernel
lemma sub_32 : SubRefute 238551950 6 :=
  prove_submat chk_32 (ball_cons sub_1 (ball_nil)) ok_32
def inpw_33 : List W := [⟨35,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨2240,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨9175040,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨587202560,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨17039425,0x3ff,0x5294a5294,0x16b,0x5294a516b,0,0,0⟩,⟨34078850,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0,0,0⟩,⟨545261600,0x7c1ff8000,0x84210842,0x741de8000,0x745de8842,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 596379875 578816193 17563682 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 596379875 578816193 17563682 0x7ffffffff 32 32 6 [(596377635,6)] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 6) = true := by decide +kernel
lemma sub_33 : SubRefute 596379875 6 :=
  prove_submat chk_33 (ball_cons sub_13 (ball_nil)) ok_33
def inpw_34 : List W := [⟨38,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨2432,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨9961472,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨637534208,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨34078850,0x3e0003e0,0x14a5294a5,0x34000340,0x174529745,0,0,0⟩,⟨68157700,0x7c1f,0x6318c6318,0x1c07,0x6318c1f07,0,0,0⟩,⟨545261600,0x7c1ff8000,0x84210842,0x741de8000,0x745de8842,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 647498150 578816388 68681762 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 647498150 578816388 68681762 0x7ffffffff 32 32 6 [(647495718,6)] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 6) = true := by decide +kernel
lemma sub_34 : SubRefute 647498150 6 :=
  prove_submat chk_34 (ball_cons sub_14 (ball_nil)) ok_34
def inpw_35 : List W := [⟨39,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨10223616,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,⟨654311424,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039361,0x7f,0x244891224,0x5b,0x24489125b,0,0,0⟩,⟨34078722,0xfe00000,0x91224489,0xec00000,0x9ec24489,0,0,0⟩,⟨68157444,0x3f80,0x50a142850,0x1780,0x50a1417d0,1,0,1⟩,⟨545259552,0x7f01fc000,0x20408102,0x7d01f4000,0x7d05f4102,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 664535079 578813957 85721122 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 664535079 578813957 85721122 0x7ffffffff 32 32 6 [(596377635,6)] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 6) = true := by decide +kernel
lemma sub_35 : SubRefute 664535079 6 :=
  prove_submat chk_35 (ball_cons sub_13 (ball_nil)) ok_35
def inpw_36 : List W := [⟨41,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨2624,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨10747904,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨687865856,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨17039425,0xfff,0x618618618,0x9e7,0x6186189e7,0,0,0⟩,⟨136315400,0xfc0000,0x965965965,0x680000,0x9656a5965,0,0,0⟩,⟨545261600,0xfff03f000,0x82082082,0xf7d03d000,0xf7d0bd082,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 698616425 547358785 151257640 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 698616425 547358785 151257640 0xfffffffff 32 32 6 [(10750569,6)] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 6) = true := by decide +kernel
lemma sub_36 : SubRefute 698616425 6 :=
  prove_submat chk_36 (ball_cons sub_4 (ball_nil)) ok_36
def inpw_37 : List W := [⟨42,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨2688,0xfff,0x208208208,0xdf7,0x208208df7,0,0,0⟩,⟨11010048,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨704643072,0xfff000000,0x820820820,0x7df000000,0x7df820820,1,0,1⟩,⟨34078850,0x3f00003f,0x451451451,0x2e00002e,0x46e45146e,0,0,0⟩,⟨136315400,0x3f000,0xaaaaaaaaa,0x15000,0xaaaa95aaa,0,0,0⟩,⟨545261600,0xfc0fc0fc0,0x104104104,0xec0ec0ec0,0xec4ec4ec4,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 715655850 580913280 134742570 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 715655850 580913280 134742570 0xfffffffff 32 32 5 [(11012778,5)] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 5) = true := by decide +kernel
lemma sub_37 : SubRefute 715655850 5 :=
  prove_submat chk_37 (ball_cons sub_5 (ball_nil)) ok_37
def inpw_38 : List W := [⟨2688,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨172032,0x0,0x38e38e38e,0x0,0x38e38e38e,0,0,0⟩,⟨11010048,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨704643072,0xfff000000,0x820820820,0x7df000000,0x7df820820,1,0,1⟩,⟨34087040,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0,0,0⟩,⟨136348160,0x3f000,0x965965965,0x1a000,0x96595a965,0,0,0⟩,⟨545392640,0xfc0fc0fc0,0x208208208,0xdc0dc0dc0,0xdc8dc8dc8,0,0,0⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 715827840 580913280 134914560 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 715827840 580913280 134914560 0xfffffffff 32 32 5 [(11184768,5)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 5) = true := by decide +kernel
lemma sub_38 : SubRefute 715827840 5 :=
  prove_submat chk_38 (ball_cons sub_6 (ball_nil)) ok_38
def inpw_39 : List W := [⟨43,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨11272192,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨721420288,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039361,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨34078722,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0,0,0⟩,⟨136314888,0x3f80,0x42850a142,0x1e80,0x428509ec2,1,0,1⟩,⟨545259552,0x7f01fc000,0x40810204,0x7b01ec000,0x7b09ec204,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 732692523 580911105 151781418 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 732692523 580911105 151781418 0x7ffffffff 32 32 6 [(596377635,6)] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 6) = true := by decide +kernel
lemma sub_39 : SubRefute 732692523 6 :=
  prove_submat chk_39 (ball_cons sub_13 (ball_nil)) ok_39
def inpw_40 : List W := [⟨2752,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨11272192,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨721420288,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17039424,0x1f,0x294a5294a,0x15,0x294a52955,0,0,0⟩,⟨34078848,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨136315392,0xf8000,0x46318c631,0x70000,0x463174631,0,0,0⟩,⟨545261568,0x7c1f07c00,0x0,0x7c1f07c00,0x7c1f07c00,1,0,1⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 732695232 580913344 151781888 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 732695232 580913344 151781888 0x7ffffffff 32 32 6 [(187433664,6)] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 6) = true := by decide +kernel
lemma sub_40 : SubRefute 732695232 6 :=
  prove_submat chk_40 (ball_cons sub_10 (ball_nil)) ok_40
def inpw_41 : List W := [⟨44,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨2816,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨11534336,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨738197504,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨68157700,0xfff,0x618618618,0x9e7,0x6186189e7,0,0,0⟩,⟨136315400,0xfc0000,0x965965965,0x680000,0x9656a5965,0,0,0⟩,⟨545261600,0xfff03f000,0x82082082,0xf7d03d000,0xf7d0bd082,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 749734700 547358980 202375720 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 749734700 547358980 202375720 0xfffffffff 32 32 6 [(11537196,6)] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 6) = true := by decide +kernel
lemma sub_41 : SubRefute 749734700 6 :=
  prove_submat chk_41 (ball_cons sub_7 (ball_nil)) ok_41
def inpw_42 : List W := [⟨46,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨12058624,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨771751936,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨34078722,0xfe00000,0x91224489,0xec00000,0x9ec24489,0,0,0⟩,⟨68157444,0x7f,0x3060c1830,0x4f,0x3060c184f,0,0,0⟩,⟨136314888,0x3f80,0x42850a142,0x1e80,0x428509ec2,1,0,1⟩,⟨545259552,0x7f01fc000,0x40810204,0x7b01ec000,0x7b09ec204,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 783810606 580911108 202899498 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 783810606 580911108 202899498 0x7ffffffff 32 32 6 [(647495718,6)] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 6) = true := by decide +kernel
lemma sub_42 : SubRefute 783810606 6 :=
  prove_submat chk_42 (ball_cons sub_14 (ball_nil)) ok_42
def inpw_43 : List W := [⟨2944,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨12058624,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨771751936,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨34078848,0x3e00001f,0x84210842,0x3a00001d,0xba21085d,0,0,0⟩,⟨68157696,0x3e0,0x318c6318c,0x260,0x318c6326c,0,0,0⟩,⟨136315392,0xf8000,0x46318c631,0x70000,0x463174631,0,0,0⟩,⟨545261568,0x7c1f07c00,0x0,0x7c1f07c00,0x7c1f07c00,1,0,1⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 783813504 580913536 202899968 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 783813504 580913536 202899968 0x7ffffffff 32 32 6 [(238551936,6)] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 6) = true := by decide +kernel
lemma sub_43 : SubRefute 783813504 6 :=
  prove_submat chk_43 (ball_cons sub_11 (ball_nil)) ok_43
def inpw_44 : List W := [⟨56,0x0,0x70e1c387,0x0,0x70e1c387,0,0,0⟩,⟨3584,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨14680064,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨939524096,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨136315400,0x1fc000,0x2952a54a9,0x158000,0x2953594a9,0,0,0⟩,⟨272630800,0x7f,0x52a54a952,0x2d,0x52a54a92d,0,0,0⟩,⟨545261600,0x7ffe03f80,0x40810204,0x7bf603d80,0x7bf613d84,0,0,0⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 954207800 547359744 406848056 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 954207800 547359744 406848056 0x7ffffffff 32 32 5 [(14683704,5)] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 5) = true := by decide +kernel
lemma sub_44 : SubRefute 954207800 5 :=
  prove_submat chk_44 (ball_cons sub_8 (ball_nil)) ok_44
def inpw_45 : List W := [⟨3584,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨229376,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨14680064,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨939524096,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨136348160,0x1fc000,0x23468d1a3,0x170000,0x2347711a3,0,0,0⟩,⟨272696320,0x7f,0x54a952a54,0x2b,0x54a952a2b,0,0,0⟩,⟨545392640,0x7ffe03f80,0x81020408,0x77ee03b80,0x77ee23b88,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 954437120 547359744 407077376 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 954437120 547359744 407077376 0x7ffffffff 32 32 5 [(14913024,5)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 5) = true := by decide +kernel
lemma sub_45 : SubRefute 954437120 5 :=
  prove_submat chk_45 (ball_cons sub_9 (ball_nil)) ok_45
def inpw_46 : List W := [⟨3712,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨15204352,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨973078528,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨34078848,0x3e00001f,0x84210842,0x3a00001d,0xba21085d,0,0,0⟩,⟨136315392,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨272630784,0x3e0,0x5294a5294,0x160,0x5294a5174,0,0,0⟩,⟨545261568,0x7c1f07c00,0x0,0x7c1f07c00,0x7c1f07c00,1,0,1⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 988286592 580914304 407372288 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 988286592 580914304 407372288 0x7ffffffff 32 32 6 [(443025024,6)] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 988286592 6 :=
  prove_submat chk_46 (ball_cons sub_12 (ball_nil)) ok_46
def inpw_47 : List W := [⟨11,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨704,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨2883584,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨11811160064,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074004033,0x3fff,0x2850a1428,0x2bd7,0x2850a2bd7,0,0,0⟩,⟨2148008066,0x7f01fc000,0x112244891,0x6e01b8000,0x6e23b8891,0,0,0⟩,⟨8592032264,0xfe00000,0x468d1a346,0x7200000,0x46731a346,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 11814044363 2149580993 9664463370 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 11814044363 2149580993 9664463370 0x7ffffffff 32 32 6 [(2884299,6)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 6) = true := by decide +kernel
lemma sub_47 : SubRefute 11814044363 6 :=
  prove_submat chk_47 (ball_cons sub_0 (ball_nil)) ok_47
def inpw_48 : List W := [⟨14,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨896,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨3670016,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨15032385536,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨2148008066,0x7f0003f80,0x91224489,0x760003b00,0x761227b09,0,0,0⟩,⟨4296016132,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨8592032264,0xfe00000,0x468d1a346,0x7200000,0x46731a346,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 15036056462 2149581188 12886475274 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 15036056462 2149581188 12886475274 0x7ffffffff 32 32 6 [(3670926,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 6) = true := by decide +kernel
lemma sub_48 : SubRefute 15036056462 6 :=
  prove_submat chk_48 (ball_cons sub_1 (ball_nil)) ok_48
def inpw_49 : List W := [⟨35,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨2240,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨587202560,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0,0,0⟩,⟨37580963840,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨1090519105,0x3ff,0x318c6318c,0x273,0x318c63273,0,0,0⟩,⟨2181038210,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0,0,0⟩,⟨34896611360,0x3e0f8000,0x4a5294a52,0x1a068000,0x49b26ca52,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 38168168675 2717911233 35450257442 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 38168168675 2717911233 35450257442 0x7ffffffff 32 32 6 [(38168166435,6)] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 6) = true := by decide +kernel
lemma sub_49 : SubRefute 38168168675 6 :=
  prove_submat chk_49 (ball_cons sub_18 (ball_nil)) ok_49
def inpw_50 : List W := [⟨35,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨9175040,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨587202560,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨37580963840,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1090781185,0x7f,0x3468d1a34,0x4b,0x3468d1a4b,0,0,0⟩,⟨2181562370,0x7f01fc000,0x91224489,0x7601d8000,0x7613d8489,0,0,0⟩,⟨34904997920,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 38177341475 2726297601 35451043874 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 38177341475 2726297601 35451043874 0x7ffffffff 32 32 6 [(596377635,6)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 6) = true := by decide +kernel
lemma sub_50 : SubRefute 38177341475 6 :=
  prove_submat chk_50 (ball_cons sub_13 (ball_nil)) ok_50
def inpw_51 : List W := [⟨38,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨2432,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨637534208,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0,0,0⟩,⟨40802189312,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨2181038210,0x7c1f003e0,0x42108421,0x781e003c0,0x783e087c1,0,0,0⟩,⟨4362076420,0x7c1f,0x318c6318c,0x4c13,0x318c64d93,0,0,0⟩,⟨34896611360,0x3e0f8000,0x4a5294a52,0x1a068000,0x49b26ca52,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 41439725990 2717911428 38721814562 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 41439725990 2717911428 38721814562 0x7ffffffff 32 32 6 [(41439723558,6)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 6) = true := by decide +kernel
lemma sub_51 : SubRefute 41439725990 6 :=
  prove_submat chk_51 (ball_cons sub_19 (ball_nil)) ok_51
def inpw_52 : List W := [⟨38,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨9961472,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨637534208,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨40802189312,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨2181562370,0x7f01fc000,0x50a14285,0x7a01e8000,0x7a0be8285,0,0,0⟩,⟨4363124740,0x7f,0x3870e1c38,0x47,0x3870e1c47,0,0,0⟩,⟨34904997920,0xfe03f80,0x42850a142,0x7a01e80,0x427b09ec2,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 41449685030 2726297604 38723387426 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 41449685030 2726297604 38723387426 0x7ffffffff 32 32 6 [(647495718,6)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 6) = true := by decide +kernel
lemma sub_52 : SubRefute 41449685030 6 :=
  prove_submat chk_52 (ball_cons sub_14 (ball_nil)) ok_52
def inpw_53 : List W := [⟨41,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2624,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨10747904,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0,0,0⟩,⟨44023414784,0x0,0x70e1c3870,0x0,0x70e1c3870,1,0,1⟩,⟨1074004033,0x3fff,0x183060c18,0x33e7,0x1830633e7,0,0,0⟩,⟨8592032264,0xfe00000,0x254a952a5,0xb400000,0x25b4952a5,0,0,0⟩,⟨34368129056,0x7f01fc000,0x42850a142,0x3d00f4000,0x3d84f6142,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 44034165353 10487873 44023677480 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 44034165353 10487873 44023677480 0x7ffffffff 32 32 6 [(10750569,6)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 44034165353 6 :=
  prove_submat chk_53 (ball_cons sub_4 (ball_nil)) ok_53
def inpw_54 : List W := [⟨42,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨2688,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨11010048,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨45097156608,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2148008066,0x7f000007f,0x112244891,0x6e000006e,0x6e22448ee,0,0,0⟩,⟨8592032264,0x1fc000,0x2a54a952a,0x154000,0x2a555552a,0,0,0⟩,⟨34368129056,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 45108169386 2157971584 42950197802 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 45108169386 2157971584 42950197802 0x7ffffffff 32 32 6 [(45108169344,6)] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 45108169386 6 :=
  prove_submat chk_54 (ball_cons sub_20 (ball_nil)) ok_54
def inpw_55 : List W := [⟨2688,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨172032,0x0,0xe1c3870e,0x0,0xe1c3870e,1,0,1⟩,⟨11010048,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨45097156608,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2148016256,0x7f000007f,0x122448912,0x6d000006d,0x6d244896d,0,0,0⟩,⟨8592065024,0x1fc000,0x254a952a5,0x168000,0x254b692a5,0,0,0⟩,⟨34368260096,0xfe03f80,0x489122448,0x6e01b80,0x486f21bc8,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 45108341376 2157971584 42950369792 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 45108341376 2157971584 42950369792 0x7ffffffff 32 32 6 [(45108169344,6)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 45108341376 6 :=
  prove_submat chk_55 (ball_cons sub_20 (ball_nil)) ok_55
def inpw_56 : List W := [⟨42,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨11010048,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨704643072,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨45097156608,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181562370,0x7f01fc000,0x91224489,0x7601d8000,0x7613d8489,0,0,0⟩,⟨8726249480,0x7f,0x3264c9932,0x4d,0x3264c994d,0,0,0⟩,⟨34904997920,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 45812809770 2728394752 43084415018 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 45812809770 2728394752 43084415018 0x7ffffffff 32 32 6 [(45812809728,6)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 45812809770 6 :=
  prove_submat chk_56 (ball_cons sub_21 (ball_nil)) ok_56
def inpw_57 : List W := [⟨172032,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨11010048,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨704643072,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨45097156608,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181570560,0x7f01fc000,0x91224489,0x7601d8000,0x7613d8489,0,0,0⟩,⟨8726282240,0x7f,0x3264c9932,0x4d,0x3264c994d,0,0,0⟩,⟨34905128960,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 45812981760 2728394752 43084587008 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 45812981760 2728394752 43084587008 0x7ffffffff 32 32 6 [(45812809728,6)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 6) = true := by decide +kernel
lemma sub_57 : SubRefute 45812981760 6 :=
  prove_submat chk_57 (ball_cons sub_21 (ball_nil)) ok_57
def inpw_58 : List W := [⟨2752,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨11272192,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨46170898432,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1074004032,0x3f,0x28a28a28a,0x35,0x28a28a2b5,0,0,0⟩,⟨2148008064,0xfc0000fc0,0x104104104,0xec0000ec0,0xec4104ec4,0,0,0⟩,⟨8592032256,0xfc0000,0x451451451,0xb80000,0x451b91451,0,0,0⟩,⟨34368129024,0x3f03f000,0x820820820,0x1f01f000,0x81f81f820,1,0,1⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 46182173376 2157971648 44024201728 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 46182173376 2157971648 44024201728 0xfffffffff 32 32 6 [(11814044352,6)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 6) = true := by decide +kernel
lemma sub_58 : SubRefute 46182173376 6 :=
  prove_submat chk_58 (ball_cons sub_15 (ball_nil)) ok_58
def inpw_59 : List W := [⟨11272192,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨721420288,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨46170898432,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨1090781184,0x0,0x152a54a95,0x0,0x152a54a95,1,0,1⟩,⟨2181562368,0x7f01fc000,0x20408102,0x7d01f4000,0x7d05f4102,0,0,0⟩,⟨8726249472,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨34904997888,0xfe03f80,0x408102040,0x7e01f80,0x407f01fc0,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 46903590912 2728394752 44175196160 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 46903590912 2728394752 44175196160 0x7ffffffff 32 32 6 [(45812809728,6)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 6) = true := by decide +kernel
lemma sub_59 : SubRefute 46903590912 6 :=
  prove_submat chk_59 (ball_cons sub_21 (ball_nil)) ok_59
def inpw_60 : List W := [⟨44,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨2816,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨11534336,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0,0,0⟩,⟨47244640256,0x0,0x70e1c3870,0x0,0x70e1c3870,1,0,1⟩,⟨4296016132,0x3fff,0x183060c18,0x33e7,0x1830633e7,0,0,0⟩,⟨8592032264,0xfe00000,0x254a952a5,0xb400000,0x25b4952a5,0,0,0⟩,⟨34368129056,0x7f01fc000,0x42850a142,0x3d00f4000,0x3d84f6142,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 47256177452 10488068 47245689384 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 47256177452 10488068 47245689384 0x7ffffffff 32 32 6 [(11537196,6)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 6) = true := by decide +kernel
lemma sub_60 : SubRefute 47256177452 6 :=
  prove_submat chk_60 (ball_cons sub_7 (ball_nil)) ok_60
def inpw_61 : List W := [⟨2944,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨12058624,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨49392123904,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2148008064,0xfc000003f,0x82082082,0xf4000003d,0xf420820bd,0,0,0⟩,⟨4296016128,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0,0,0⟩,⟨8592032256,0xfc0000,0x451451451,0xb80000,0x451b91451,0,0,0⟩,⟨34368129024,0x3f03f000,0x820820820,0x1f01f000,0x81f81f820,1,0,1⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 49404185472 2157971840 47246213632 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 49404185472 2157971840 47246213632 0xfffffffff 32 32 6 [(15036056448,6)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 6) = true := by decide +kernel
lemma sub_61 : SubRefute 49404185472 6 :=
  prove_submat chk_61 (ball_cons sub_16 (ball_nil)) ok_61
def inpw_62 : List W := [⟨12058624,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨771751936,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨49392123904,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2181562368,0x7f01fc000,0x10204081,0x7e01f8000,0x7e03f8081,0,0,0⟩,⟨4363124736,0x0,0x162c58b16,0x0,0x162c58b16,1,0,1⟩,⟨8726249472,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨34904997888,0xfe03f80,0x408102040,0x7e01f80,0x407f01fc0,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 50175934464 2728394752 47447539712 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 50175934464 2728394752 47447539712 0x7ffffffff 32 32 6 [(45812809728,6)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 6) = true := by decide +kernel
lemma sub_62 : SubRefute 50175934464 6 :=
  prove_submat chk_62 (ball_cons sub_21 (ball_nil)) ok_62
def inpw_63 : List W := [⟨50,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨3200,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨838860800,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨53687091200,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨2181038210,0xfc0fc003f,0x41041041,0xf80f8003e,0xf81f8107e,0,0,0⟩,⟨17448305680,0xfc0,0x69a69a69a,0x940,0x69a69a95a,0,0,0⟩,⟨34896611360,0x3f03f000,0x924924924,0x1b01b000,0x91b91b924,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 54525955250 2717912192 51808043058 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 54525955250 2717912192 51808043058 0xfffffffff 0 0 4 [] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 4) = true := by decide +kernel
lemma sub_63 : SubRefute 54525955250 4 :=
  prove_submat chk_63 (ball_nil) ok_63
def inpw_64 : List W := [⟨3200,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨204800,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨838860800,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨53687091200,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨2181046400,0xfc0fc003f,0x41041041,0xf80f8003e,0xf81f8107e,0,0,0⟩,⟨17448371200,0xfc0,0x69a69a69a,0x940,0x69a69a95a,0,0,0⟩,⟨34896742400,0x3f03f000,0x924924924,0x1b01b000,0x91b91b924,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 54526160000 2717912192 51808247808 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 54526160000 2717912192 51808247808 0xfffffffff 0 0 4 [] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 4) = true := by decide +kernel
lemma sub_64 : SubRefute 54526160000 4 :=
  prove_submat chk_64 (ball_nil) ok_64
def inpw_65 : List W := [⟨3200,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨13107200,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨838860800,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0,0,0⟩,⟨53687091200,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨2181562496,0x7c1f0001f,0x42108421,0x781e0001e,0x783e0843e,0,0,0⟩,⟨17452499968,0x3e0,0x39ce739ce,0x220,0x39ce73a2e,0,0,0⟩,⟨34904999936,0x3e0ffc00,0x421084210,0x1e07bc00,0x41f07be10,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 54539062400 2726300800 51812761600 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 54539062400 2726300800 51812761600 0x7ffffffff 32 32 5 [(54539059200,5)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 5) = true := by decide +kernel
lemma sub_65 : SubRefute 54539062400 5 :=
  prove_submat chk_65 (ball_cons sub_22 (ball_nil)) ok_65
def inpw_66 : List W := [⟨3584,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨14680064,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨939524096,0x7f0000000,0xc183060c,0x730000000,0x73183060c,1,0,1⟩,⟨60129542144,0x0,0x70e1c3870,0x0,0x70e1c3870,0,0,0⟩,⟨8726249984,0x1fc000,0x152a54a95,0x1a8000,0x152ba8a95,0,0,0⟩,⟨17452499968,0x7f,0x2a54a952a,0x55,0x2a54a9555,0,0,0⟩,⟨34904999936,0x7ffe03f80,0x408102040,0x3f7e01f80,0x3f7f01fc0,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 61083749888 547359744 60536390144 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 61083749888 547359744 60536390144 0x7ffffffff 32 32 5 [(60144225792,5)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 5) = true := by decide +kernel
lemma sub_66 : SubRefute 61083749888 5 :=
  prove_submat chk_66 (ball_cons sub_23 (ball_nil)) ok_66
def inpw_67 : List W := [⟨3712,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨15204352,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨62277025792,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2148008064,0xfc000003f,0x82082082,0xf4000003d,0xf420820bd,0,0,0⟩,⟨8592032256,0xfc0000,0x249249249,0xd80000,0x249d89249,0,0,0⟩,⟨17184064512,0xfc0,0x514514514,0xac0,0x514514ad4,0,0,0⟩,⟨34368129024,0x3f03f000,0x820820820,0x1f01f000,0x81f81f820,1,0,1⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 62292233856 2157972608 60134261248 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 62292233856 2157972608 60134261248 0xfffffffff 32 32 6 [(27924104832,6)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 6) = true := by decide +kernel
lemma sub_67 : SubRefute 62292233856 6 :=
  prove_submat chk_67 (ball_cons sub_17 (ball_nil)) ok_67
def inpw_68 : List W := [⟨15204352,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨973078528,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨62277025792,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2181562368,0x7f01fc000,0x10204081,0x7e01f8000,0x7e03f8081,0,0,0⟩,⟨8726249472,0x7f,0x142850a14,0x6b,0x142850a6b,0,0,0⟩,⟨17452498944,0x0,0x2a54a952a,0x0,0x2a54a952a,1,0,1⟩,⟨34904997888,0xfe03f80,0x408102040,0x7e01f80,0x407f01fc0,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 63265308672 2728394752 60536913920 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 63265308672 2728394752 60536913920 0x7ffffffff 32 32 6 [(45812809728,6)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 6) = true := by decide +kernel
lemma sub_68 : SubRefute 63265308672 6 :=
  prove_submat chk_68 (ball_cons sub_21 (ball_nil)) ok_68
def inpw_69 : List W := [⟨47,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨3008,0x3ffffffc000,0x10204081020408,0x3bf7efdc000,0x1023bf7efdc408,0,0,0⟩,⟨12320768,0xfffc0000000000,0xe1c3870e1c3870,0x1e3c0000000000,0x1e3f870e1c3870,0,0,0⟩,⟨262209,0x1fc07f,0x20408102040810,0x1bc06f,0x204081021bc86f,0,0,0⟩,⟨524418,0xfe00000,0x42850a142850a1,0xbc00000,0x42850a1bc850a1,0,0,0⟩,⟨1048836,0x7f0003f80,0x81020408102040,0x3f0001f80,0x810203f8101fc0,1,0,1⟩,⟨2097672,0x1fc0000000000,0x142850a142850a,0x1d40000000000,0x15d450a142850a,0,0,0⟩,⟨8390688,0xfe03f800000000,0x8102040810204,0xf603d800000000,0xf613d840810204,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 12323823 10488261 1835562 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 12323823 10488261 1835562 0xffffffffffffff 32 32 7 [(11274987,7)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 7) = true := by decide +kernel
lemma sub_69 : SubRefute 12323823 7 :=
  prove_submat chk_69 (ball_cons sub_25 (ball_nil)) ok_69
def inpw_70 : List W := [⟨41,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨2624,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨167936,0x0,0x70381c0e07038,0x0,0x70381c0e07038,0,0,0⟩,⟨10747904,0x1ffff8000000,0x8040201008040,0x1bfdf8000000,0x81bfdf9008040,0,0,0⟩,⟨687865856,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,1,0,1⟩,⟨17043521,0x3ffff,0x190c86432190c8,0x26f37,0x190c8643226f37,0,0,0⟩,⟨136348168,0xff8000000,0x22b158ac562b15,0x750000000,0x22b15754562b15,0,0,0⟩,⟨545392672,0x3ffff007fc0000,0x4422110884422,0x3bbdd007740000,0x3bbdd117744422,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 698784361 547358785 151425576 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 698784361 547358785 151425576 0x3fffffffffffff 32 32 7 [(10918505,7)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 7) = true := by decide +kernel
lemma sub_70 : SubRefute 698784361 7 :=
  prove_submat chk_70 (ball_cons sub_24 (ball_nil)) ok_70
def inpw_71 : List W := [⟨44,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨2816,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨180224,0x0,0x70381c0e07038,0x0,0x70381c0e07038,0,0,0⟩,⟨11534336,0x1ffff8000000,0x8040201008040,0x1bfdf8000000,0x81bfdf9008040,0,0,0⟩,⟨738197504,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,1,0,1⟩,⟨68174084,0x3ffff,0x190c86432190c8,0x26f37,0x190c8643226f37,0,0,0⟩,⟨136348168,0xff8000000,0x22b158ac562b15,0x750000000,0x22b15754562b15,0,0,0⟩,⟨545392672,0x3ffff007fc0000,0x4422110884422,0x3bbdd007740000,0x3bbdd117744422,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 749914924 547358980 202555944 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 749914924 547358980 202555944 0x3fffffffffffff 32 32 7 [(11717420,7)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 7) = true := by decide +kernel
lemma sub_71 : SubRefute 749914924 7 :=
  prove_submat chk_71 (ball_cons sub_26 (ball_nil)) ok_71
def inpw_72 : List W := [⟨47,0x3ffff,0xe070381c0e07,0x3f1f8,0xe070381ff1f8,0,0,0⟩,⟨12320768,0xffffc0000,0x70381c0e07038,0xe3f1c0000,0x7038e3f1c7038,0,0,0⟩,⟨788529152,0x3ffff000000000,0x381c0e070381c0,0x7e3f000000000,0x7e3fe070381c0,0,0,0⟩,⟨17039361,0x1ff,0x9048241209048,0x1b7,0x90482412091b7,0,0,0⟩,⟨34078722,0x1ff000000000,0x2211088442211,0x1ee000000000,0x23ee088442211,0,0,0⟩,⟨68157444,0x3fe00,0x140a05028140a0,0x2be00,0x140a050282bea0,0,0,0⟩,⟨136314888,0x7fc0000,0x205028140a0502,0x3f40000,0x20502813f60502,1,0,1⟩,⟨545259552,0x3fe00ff8000000,0x804020100804,0x3f600fd8000000,0x3f604fd8100804,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 800849967 580911109 219938858 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 800849967 580911109 219938858 0x3fffffffffffff 32 32 7 [(664535079,7)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 7) = true := by decide +kernel
lemma sub_72 : SubRefute 800849967 7 :=
  prove_submat chk_72 (ball_cons sub_35 (ball_nil)) ok_72
def inpw_73 : List W := [⟨56,0x0,0x701c0701c07,0x0,0x701c0701c07,0,0,0⟩,⟨3584,0xfffff,0x80200802008,0xfdff7,0x802008fdff7,0,0,0⟩,⟨229376,0x0,0x701c0701c070,0x0,0x701c0701c070,1,0,1⟩,⟨14680064,0xfffff00000,0x802008020080,0xdff7f00000,0x80dff7f20080,0,0,0⟩,⟨939524096,0x3ff0000000000,0x300c0300c0300,0xff0000000000,0xffc0300c0300,0,0,0⟩,⟨136348168,0x3ff00000,0x1194651946519,0x2e600000,0x119466e646519,0,0,0⟩,⟨272696336,0x3ff,0x2a2a8aa2a8aa2,0x15d,0x2a2a8aa2a895d,0,0,0⟩,⟨545392672,0x3ffffc00ffc00,0x441104411044,0x3bbeec00eec00,0x3bbeec44eec44,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 954437176 547359744 407077432 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 954437176 547359744 407077432 0x3ffffffffffff 32 32 6 [(954207800,6)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 6) = true := by decide +kernel
lemma sub_73 : SubRefute 954437176 6 :=
  prove_submat chk_73 (ball_cons sub_44 (ball_nil)) ok_73
def inpw_74 : List W := [⟨704,0xfffff,0x10040100401,0xffbfe,0x100401ffbfe,0,0,0⟩,⟨45056,0x0,0xe0380e0380e,0x0,0xe0380e0380e,1,0,1⟩,⟨2883584,0x3ff00000,0x300c0300c030,0x3cf00000,0x300c3cf0c030,0,0,0⟩,⟨184549376,0xffc0000000,0xc0300c0300c0,0xcfc0000000,0xc0cfcc0300c0,0,0,0⟩,⟨11811160064,0x3ff0000000000,0x300c0300c0300,0xff0000000000,0xffc0300c0300,1,0,1⟩,⟨1090785344,0x3ff,0x1525495254952,0x2ad,0x1525495254aad,0,0,0⟩,⟨2181570688,0x3ffffc00ffc00,0x240902409024,0x3dbf6c00f6c00,0x3dbf6c24f6c24,0,0,0⟩,⟨8726282752,0x3ff00000,0x289a2689a2689,0x17600000,0x289a2576a2689,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 11998638784 2183135424 9815503360 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 11998638784 2183135424 9815503360 0x3ffffffffffff 32 32 6 [(187433664,6)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 6) = true := by decide +kernel
lemma sub_74 : SubRefute 11998638784 6 :=
  prove_submat chk_74 (ball_cons sub_10 (ball_nil)) ok_74
def inpw_75 : List W := [⟨896,0xfffff,0x10040100401,0xffbfe,0x100401ffbfe,0,0,0⟩,⟨57344,0x0,0xe0380e0380e,0x0,0xe0380e0380e,1,0,1⟩,⟨3670016,0x3ff00000,0x300c0300c030,0x3cf00000,0x300c3cf0c030,0,0,0⟩,⟨234881024,0xffc0000000,0xc0300c0300c0,0xcfc0000000,0xc0cfcc0300c0,0,0,0⟩,⟨15032385536,0x3ff0000000000,0x300c0300c0300,0xff0000000000,0xffc0300c0300,1,0,1⟩,⟨2181570688,0x3ffffc00003ff,0x120481204812,0x3edfb400003ed,0x3edfb41204bed,0,0,0⟩,⟨4363141376,0xffc00,0x1645916459164,0xa6c00,0x16459164a6d64,0,0,0⟩,⟨8726282752,0x3ff00000,0x289a2689a2689,0x17600000,0x289a2576a2689,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 15270994816 2183135616 13087859200 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 15270994816 2183135616 13087859200 0x3ffffffffffff 32 32 6 [(238551936,6)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 6) = true := by decide +kernel
lemma sub_75 : SubRefute 15270994816 6 :=
  prove_submat chk_75 (ball_cons sub_11 (ball_nil)) ok_75
def inpw_76 : List W := [⟨26,0x0,0x701c0701c07,0x0,0x701c0701c07,1,0,1⟩,⟨1664,0xfffff,0x80200802008,0xfdff7,0x802008fdff7,0,0,0⟩,⟨6815744,0x3ff00000,0x300c0300c030,0x3cf00000,0x300c3cf0c030,0,0,0⟩,⟨436207616,0xffc0000000,0xc0300c0300c0,0xcfc0000000,0xc0cfcc0300c0,0,0,0⟩,⟨27917287424,0x3ff0000000000,0x300c0300c0300,0xff0000000000,0xffc0300c0300,1,0,1⟩,⟨2181562498,0x3ffffc00003ff,0x110441104411,0x3eefb800003ee,0x3eefb811047ee,0,0,0⟩,⟨8726249992,0x3ff00000,0x14a5294a5294a,0x2b500000,0x14a52ab55294a,0,0,0⟩,⟨17452499984,0xffc00,0x2a4a92a4a92a4,0x56c00,0x2a4a92a456ea4,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 28360312474 2183136384 26177176090 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 28360312474 2183136384 26177176090 0x3ffffffffffff 32 32 6 [(443025024,6)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 6) = true := by decide +kernel
lemma sub_76 : SubRefute 28360312474 6 :=
  prove_submat chk_76 (ball_cons sub_12 (ball_nil)) ok_76
def inpw_77 : List W := [⟨1664,0xfffff,0x10040100401,0xffbfe,0x100401ffbfe,0,0,0⟩,⟨106496,0x0,0xe0380e0380e,0x0,0xe0380e0380e,1,0,1⟩,⟨6815744,0x3ff00000,0x300c0300c030,0x3cf00000,0x300c3cf0c030,0,0,0⟩,⟨436207616,0xffc0000000,0xc0300c0300c0,0xcfc0000000,0xc0cfcc0300c0,0,0,0⟩,⟨27917287424,0x3ff0000000000,0x300c0300c0300,0xff0000000000,0xffc0300c0300,1,0,1⟩,⟨2181570688,0x3ffffc00003ff,0x120481204812,0x3edfb400003ed,0x3edfb41204bed,0,0,0⟩,⟨8726282752,0x3ff00000,0x1455154551545,0x2ba00000,0x145516ba51545,0,0,0⟩,⟨17452565504,0xffc00,0x2a8aa2a8aa2a8,0x55c00,0x2a8aa2a855ea8,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 28360418944 2183136384 26177282560 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 28360418944 2183136384 26177282560 0x3ffffffffffff 32 32 6 [(443025024,6)] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 6) = true := by decide +kernel
lemma sub_77 : SubRefute 28360418944 6 :=
  prove_submat chk_77 (ball_cons sub_12 (ball_nil)) ok_77
def inpw_78 : List W := [⟨35,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2240,0xfffff80,0x0,0xfffff80,0xfffff80,0,0,0⟩,⟨9175040,0x7f0000000,0x183060c183060c,0x730000000,0x1830673183060c,0,0,0⟩,⟨587202560,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,0,0,0⟩,⟨37580963840,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,1,0,1⟩,⟨1090781249,0x3fff,0x68d1a3468d1a34,0x25cb,0x68d1a3468d25cb,0,0,0⟩,⟨2181562498,0xfe03f8001fc000,0x12244891224489,0xec03b0001d8000,0xec27b0913d8489,0,0,0⟩,⟨34904999968,0x1fc07ffe00000,0x850a142850a142,0xf403d7a00000,0x84f613d7b0a142,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 38177343715 2726299841 35451043874 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 38177343715 2726299841 35451043874 0xffffffffffffff 32 32 7 [(596379875,7)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 7) = true := by decide +kernel
lemma sub_78 : SubRefute 38177343715 7 :=
  prove_submat chk_78 (ball_cons sub_33 (ball_nil)) ok_78
def inpw_79 : List W := [⟨38,0x7f,0x60c183060c183,0x7c,0x60c183060c1fc,0,0,0⟩,⟨2432,0xfffff80,0x0,0xfffff80,0xfffff80,0,0,0⟩,⟨9961472,0x7f0000000,0x183060c183060c,0x730000000,0x1830673183060c,0,0,0⟩,⟨637534208,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,0,0,0⟩,⟨40802189312,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,1,0,1⟩,⟨2181562498,0xfe03f800003f80,0xa142850a14285,0xf403d000003d00,0xf417d050a17d05,0,0,0⟩,⟨4363124996,0x1fc07f,0x70e1c3870e1c38,0x11c047,0x70e1c38711dc47,0,0,0⟩,⟨34904999968,0x1fc07ffe00000,0x850a142850a142,0xf403d7a00000,0x84f613d7b0a142,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 41449687462 2726300036 38723387426 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 41449687462 2726300036 38723387426 0xffffffffffffff 32 32 7 [(647498150,7)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 7) = true := by decide +kernel
lemma sub_79 : SubRefute 41449687462 7 :=
  prove_submat chk_79 (ball_cons sub_34 (ball_nil)) ok_79
def inpw_80 : List W := [⟨41,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨2624,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨10747904,0x1ffff8000000,0x1008040201008,0x1f7fb8000000,0x11f7fb8201008,0,0,0⟩,⟨687865856,0x3fe00000000000,0x6030180c06030,0x39e00000000000,0x39e30180c06030,0,0,0⟩,⟨44023414784,0x0,0x381c0e070381c0,0x0,0x381c0e070381c0,1,0,1⟩,⟨1090781249,0x3ffff,0xb0582c160b058,0x34fa7,0xb0582c1634fa7,0,0,0⟩,⟨8726249992,0xff8000000,0x14aa552a954aa5,0xad0000000,0x14aa5ad2954aa5,0,0,0⟩,⟨34904999968,0x3ffff007fc0000,0x205028140a0502,0x1fafd003f40000,0x1fafd813f60502,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 44722031209 547358785 44174672424 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 44722031209 547358785 44174672424 0x3fffffffffffff 32 32 7 [(698616425,7)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 7) = true := by decide +kernel
lemma sub_80 : SubRefute 44722031209 7 :=
  prove_submat chk_80 (ball_cons sub_36 (ball_nil)) ok_80
def inpw_81 : List W := [⟨44,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨2816,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,0,0,0⟩,⟨11534336,0x1ffff8000000,0x1008040201008,0x1f7fb8000000,0x11f7fb8201008,0,0,0⟩,⟨738197504,0x3fe00000000000,0x6030180c06030,0x39e00000000000,0x39e30180c06030,0,0,0⟩,⟨47244640256,0x0,0x381c0e070381c0,0x0,0x381c0e070381c0,1,0,1⟩,⟨4363124996,0x3ffff,0xb0582c160b058,0x34fa7,0xb0582c1634fa7,0,0,0⟩,⟨8726249992,0xff8000000,0x14aa552a954aa5,0xad0000000,0x14aa5ad2954aa5,0,0,0⟩,⟨34904999968,0x3ffff007fc0000,0x205028140a0502,0x1fafd003f40000,0x1fafd813f60502,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 47994374956 547358980 47447015976 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 47994374956 547358980 47447015976 0x3fffffffffffff 32 32 7 [(749734700,7)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 7) = true := by decide +kernel
lemma sub_81 : SubRefute 47994374956 7 :=
  prove_submat chk_81 (ball_cons sub_41 (ball_nil)) ok_81
def inpw_82 : List W := [⟨56,0x0,0x701c0701c07,0x0,0x701c0701c07,0,0,0⟩,⟨3584,0xfffff,0x80200802008,0xfdff7,0x802008fdff7,0,0,0⟩,⟨14680064,0xfffff00000,0x100401004010,0xfbfef00000,0x10fbfef04010,0,0,0⟩,⟨939524096,0x3ff0000000000,0x601806018060,0x39f0000000000,0x39f1806018060,0,0,0⟩,⟨60129542144,0x0,0x380e0380e0380,0x0,0x380e0380e0380,1,0,1⟩,⟨8726249992,0x3ff00000,0xa92a4a92a4a9,0x35600000,0xa92a7562a4a9,0,0,0⟩,⟨17452499984,0x3ff,0x1525495254952,0x2ad,0x1525495254aad,0,0,0⟩,⟨34904999968,0x3ffffc00ffc00,0x2048120481204,0x1fb7ec007ec00,0x1fb7ee047ee04,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 61083749944 547359744 60536390200 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 61083749944 547359744 60536390200 0x3ffffffffffff 32 32 6 [(954207800,6)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 6) = true := by decide +kernel
lemma sub_82 : SubRefute 61083749944 6 :=
  prove_submat chk_82 (ball_cons sub_44 (ball_nil)) ok_82
def inpw_83 : List W := [⟨3584,0xfffff,0x10040100401,0xffbfe,0x100401ffbfe,0,0,0⟩,⟨229376,0x0,0xe0380e0380e,0x0,0xe0380e0380e,0,0,0⟩,⟨14680064,0xfffff00000,0x100401004010,0xfbfef00000,0x10fbfef04010,0,0,0⟩,⟨939524096,0x3ff0000000000,0x601806018060,0x39f0000000000,0x39f1806018060,0,0,0⟩,⟨60129542144,0x0,0x380e0380e0380,0x0,0x380e0380e0380,1,0,1⟩,⟨8726282752,0x3ff00000,0xa328ca328ca3,0x35c00000,0xa328f5c28ca3,0,0,0⟩,⟨17452565504,0x3ff,0x1545515455154,0x2ab,0x15455154552ab,0,0,0⟩,⟨34905131008,0x3ffffc00ffc00,0x2088220882208,0x1f77dc007dc00,0x1f77de087de08,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 61083979264 547359744 60536619520 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 61083979264 547359744 60536619520 0x3ffffffffffff 32 32 6 [(954437120,6)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 6) = true := by decide +kernel
lemma sub_83 : SubRefute 61083979264 6 :=
  prove_submat chk_83 (ball_cons sub_45 (ball_nil)) ok_83
def inpw_84 : List W := [⟨45,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨2880,0x1ffffffc0000,0x100804020100804,0x1fbfdfec0000,0x1009fbfdfec0804,0,0,0⟩,⟨184320,0x0,0x1e0f0783c1e0f078,0x0,0x1e0f0783c1e0f078,0,0,0⟩,⟨11796480,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨266305,0x7fc01ff,0x2211088442211088,0x5dc0177,0x2211088445dd1177,0,0,0⟩,⟨1065220,0xff803fe00,0x4422110884422110,0x77801de00,0x442211077c41df10,1,0,1⟩,⟨2130440,0x3fe00000000000,0x944a25128944a25,0x3b400000000000,0x97b425128944a25,0,0,0⟩,⟨8521760,0x7fc01ff000000000,0x1088442211088442,0x6f401bd000000000,0x6f485bd211088442,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 11983725 10488133 1495592 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 11983725 10488133 1495592 0x7fffffffffffffff 32 32 7 [(10918505,7)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 7) = true := by decide +kernel
lemma sub_84 : SubRefute 11983725 7 :=
  prove_submat chk_84 (ball_cons sub_24 (ball_nil)) ok_84
def inpw_85 : List W := [⟨27,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨1728,0xfffffffc00,0x20080200802008,0xfdff7fdc00,0x2008fdff7fdc08,0,0,0⟩,⟨7077888,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨452984832,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨17039425,0xfffff,0x240902409024090,0xdbf6f,0x2409024090dbf6f,0,0,0⟩,⟨34078850,0xffc00003ff00000,0x84210842108421,0xf7800003de00000,0xf7821087de08421,0,0,0⟩,⟨136315400,0x3ff0000000000,0x4290a4290a4290a,0x2f50000000000,0x42af54290a4290a,0,0,0⟩,⟨272630800,0xffc0000000,0x912449124491244,0x6ec0000000,0x912446ee4491244,1,0,1⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 460064475 35652801 424411674 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 460064475 35652801 424411674 0xfffffffffffffff 32 32 7 [(187433675,7)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 7) = true := by decide +kernel
lemma sub_85 : SubRefute 460064475 7 :=
  prove_submat chk_85 (ball_cons sub_31 (ball_nil)) ok_85
def inpw_86 : List W := [⟨30,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨1920,0xfffffffc00,0x20080200802008,0xfdff7fdc00,0x2008fdff7fdc08,0,0,0⟩,⟨7864320,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨503316480,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨34078850,0xffc0000000ffc00,0x44110441104411,0xfb80000000fb800,0xfb81104411fb811,0,0,0⟩,⟨68157700,0x3ff003ff,0x280a0280a0280a0,0x35f0035f,0x280a02835f2835f,0,0,0⟩,⟨136315400,0x3ff0000000000,0x4290a4290a4290a,0x2f50000000000,0x42af54290a4290a,0,0,0⟩,⟨272630800,0xffc0000000,0x912449124491244,0x6ec0000000,0x912446ee4491244,1,0,1⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 511182750 35652996 475529754 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 511182750 35652996 475529754 0xfffffffffffffff 32 32 7 [(238551950,7)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 7) = true := by decide +kernel
lemma sub_86 : SubRefute 511182750 7 :=
  prove_submat chk_86 (ball_cons sub_32 (ball_nil)) ok_86
def inpw_87 : List W := [⟨39,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨2496,0x3ffffffc000,0x0,0x3ffffffc000,0x3ffffffc000,0,0,0⟩,⟨10223616,0x1fc0000000000,0x1c3870e1c3870e1c,0x18c0000000000,0x1c398ce1c3870e1c,0,0,0⟩,⟨654311424,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0,0,0⟩,⟨17039425,0x1fc07f,0x2448912244891224,0x16c05b,0x244891224496d25b,0,0,0⟩,⟨34078850,0xfe00000fe00000,0x912244891224489,0xec00000ec00000,0x9ec24489ec24489,0,0,0⟩,⟨68157700,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,1,0,1⟩,⟨545261600,0x7f01fff800000000,0x204081020408102,0x7d01f7e800000000,0x7d05f7e820408102,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 664537575 578816453 85721122 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 664537575 578816453 85721122 0x7fffffffffffffff 32 32 7 [(596379875,7)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 7) = true := by decide +kernel
lemma sub_87 : SubRefute 664537575 7 :=
  prove_submat chk_87 (ball_cons sub_33 (ball_nil)) ok_87
def inpw_88 : List W := [⟨43,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨2752,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,0,0,0⟩,⟨11272192,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨721420288,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,1,0,1⟩,⟨17039425,0xffff,0x5050505050505050,0xafaf,0x505050505050afaf,0,0,0⟩,⟨34078850,0xff000000ff0000,0x2121212121212121,0xde000000de0000,0x21de212121de2121,0,0,0⟩,⟨136315400,0xff00000000,0x8a8a8a8a8a8a8a8a,0x7500000000,0x8a8a8a758a8a8a8a,0,0,0⟩,⟨545261600,0xff00ff00ff000000,0x404040404040404,0xfb00fb00fb000000,0xfb04fb04fb040404,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 732695275 580913345 151781930 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 732695275 580913345 151781930 0xffffffffffffffff 32 32 7 [(11274987,7)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 7) = true := by decide +kernel
lemma sub_88 : SubRefute 732695275 7 :=
  prove_submat chk_88 (ball_cons sub_25 (ball_nil)) ok_88
def inpw_89 : List W := [⟨2752,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨176128,0x0,0x783c1e0f0783c1e,0x0,0x783c1e0f0783c1e,1,0,1⟩,⟨11272192,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨721420288,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17043520,0x1ff,0x28944a25128944a2,0x15d,0x28944a251289455d,0,0,0⟩,⟨34087040,0x3fe0000003fe00,0x1108844221108844,0x37600000037600,0x1137644221137644,0,0,0⟩,⟨136348160,0xff8000000,0x426130984c261309,0x7b0000000,0x42613097b4261309,0,0,0⟩,⟨545392640,0x7fc01ff007fc0000,0x402010080402010,0x7bc01ef007bc0000,0x7bc21ef087bc2010,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 732871360 580913344 151958016 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 732871360 580913344 151958016 0x7fffffffffffffff 32 32 7 [(732695232,7)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 7) = true := by decide +kernel
lemma sub_89 : SubRefute 732871360 7 :=
  prove_submat chk_89 (ball_cons sub_40 (ball_nil)) ok_89
def inpw_90 : List W := [⟨46,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨2944,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,0,0,0⟩,⟨12058624,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨771751936,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,1,0,1⟩,⟨34078850,0xff00000000ff00,0x1111111111111111,0xee00000000ee00,0x11ee11111111ee11,0,0,0⟩,⟨68157700,0xff00ff,0x6060606060606060,0x9f009f,0x60606060609f609f,0,0,0⟩,⟨136315400,0xff00000000,0x8a8a8a8a8a8a8a8a,0x7500000000,0x8a8a8a758a8a8a8a,0,0,0⟩,⟨545261600,0xff00ff00ff000000,0x404040404040404,0xfb00fb00fb000000,0xfb04fb04fb040404,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 783813550 580913540 202900010 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 783813550 580913540 202900010 0xffffffffffffffff 32 32 7 [(12061614,7)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 7) = true := by decide +kernel
lemma sub_90 : SubRefute 783813550 7 :=
  prove_submat chk_90 (ball_cons sub_28 (ball_nil)) ok_90
def inpw_91 : List W := [⟨2944,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨188416,0x0,0x783c1e0f0783c1e,0x0,0x783c1e0f0783c1e,1,0,1⟩,⟨12058624,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨771751936,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34087040,0x3fe000000001ff,0x884422110884422,0x3ba000000001dd,0x8bba221108845dd,0,0,0⟩,⟨68174080,0x3fe00,0x31188c46231188c4,0x27600,0x31188c46231276c4,0,0,0⟩,⟨136348160,0xff8000000,0x426130984c261309,0x7b0000000,0x42613097b4261309,0,0,0⟩,⟨545392640,0x7fc01ff007fc0000,0x402010080402010,0x7bc01ef007bc0000,0x7bc21ef087bc2010,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 784001920 580913536 203088384 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 784001920 580913536 203088384 0x7fffffffffffffff 32 32 7 [(783813504,7)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 7) = true := by decide +kernel
lemma sub_91 : SubRefute 784001920 7 :=
  prove_submat chk_91 (ball_cons sub_43 (ball_nil)) ok_91
def inpw_92 : List W := [⟨58,0x0,0x3c1e0f0783c1e0f,0x0,0x3c1e0f0783c1e0f,1,0,1⟩,⟨3712,0x7ffffff,0x402010080402010,0x7bfdfef,0x402010087bfdfef,0,0,0⟩,⟨15204352,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨973078528,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34078850,0x3fe000000001ff,0x844221108844221,0x3bc000000001de,0x87bc211088443de,0,0,0⟩,⟨136315400,0xff8000000,0x2492492492492492,0xb68000000,0x2492492b6a492492,0,0,0⟩,⟨272630800,0x3fe00,0x5128944a25128944,0x17600,0x5128944a25117744,0,0,0⟩,⟨545261600,0x7fc01ff007fc0000,0x201008040201008,0x7dc01f7007dc0000,0x7dc11f7047dc1008,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 988286650 580914304 407372346 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 988286650 580914304 407372346 0x7fffffffffffffff 32 32 7 [(988286592,7)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 7) = true := by decide +kernel
lemma sub_92 : SubRefute 988286650 7 :=
  prove_submat chk_92 (ball_cons sub_46 (ball_nil)) ok_92
def inpw_93 : List W := [⟨3712,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨237568,0x0,0x783c1e0f0783c1e,0x0,0x783c1e0f0783c1e,1,0,1⟩,⟨15204352,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨973078528,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34087040,0x3fe000000001ff,0x884422110884422,0x3ba000000001dd,0x8bba221108845dd,0,0,0⟩,⟨136348160,0xff8000000,0x2150a8542a150a85,0xbd0000000,0x2150a85bd2150a85,0,0,0⟩,⟨272696320,0x3fe00,0x5229148a45229148,0x16e00,0x5229148a45216f48,0,0,0⟩,⟨545392640,0x7fc01ff007fc0000,0x402010080402010,0x7bc01ef007bc0000,0x7bc21ef087bc2010,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 988524160 580914304 407609856 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 988524160 580914304 407609856 0x7fffffffffffffff 32 32 7 [(988286592,7)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 7) = true := by decide +kernel
lemma sub_93 : SubRefute 988524160 7 :=
  prove_submat chk_93 (ball_cons sub_46 (ball_nil)) ok_93
def inpw_94 : List W := [⟨27,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨1728,0xfffffffc00,0x20080200802008,0xfdff7fdc00,0x2008fdff7fdc08,0,0,0⟩,⟨7077888,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨28991029248,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨1074004033,0xfffff,0x240902409024090,0xdbf6f,0x2409024090dbf6f,0,0,0⟩,⟨2148008066,0xffc00003ff00000,0x84210842108421,0xf7800003de00000,0xf7821087de08421,0,0,0⟩,⟨8592032264,0x3ff0000000000,0x4290a4290a4290a,0x2f50000000000,0x42af54290a4290a,0,0,0⟩,⟨17184064528,0xffc0000000,0x912449124491244,0x6ec0000000,0x912446ee4491244,1,0,1⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 28998108891 2149582017 26848526874 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 28998108891 2149582017 26848526874 0xfffffffffffffff 32 32 7 [(11814044363,7)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 7) = true := by decide +kernel
lemma sub_94 : SubRefute 28998108891 7 :=
  prove_submat chk_94 (ball_cons sub_47 (ball_nil)) ok_94
def inpw_95 : List W := [⟨30,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨1920,0xfffffffc00,0x20080200802008,0xfdff7fdc00,0x2008fdff7fdc08,0,0,0⟩,⟨7864320,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨32212254720,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2148008066,0xffc0000000ffc00,0x44110441104411,0xfb80000000fb800,0xfb81104411fb811,0,0,0⟩,⟨4296016132,0x3ff003ff,0x280a0280a0280a0,0x35f0035f,0x280a02835f2835f,0,0,0⟩,⟨8592032264,0x3ff0000000000,0x4290a4290a4290a,0x2f50000000000,0x42af54290a4290a,0,0,0⟩,⟨17184064528,0xffc0000000,0x912449124491244,0x6ec0000000,0x912446ee4491244,1,0,1⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 32220120990 2149582212 30070538778 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 32220120990 2149582212 30070538778 0xfffffffffffffff 32 32 7 [(15036056462,7)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 7) = true := by decide +kernel
lemma sub_95 : SubRefute 32220120990 7 :=
  prove_submat chk_95 (ball_cons sub_48 (ball_nil)) ok_95
def inpw_96 : List W := [⟨39,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨2496,0x3ffffffc000,0x0,0x3ffffffc000,0x3ffffffc000,0,0,0⟩,⟨654311424,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,0,0,0⟩,⟨41875931136,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩,⟨1090519105,0x1fc07f,0x142850a142850a14,0x1ac06b,0x142850a1429aca6b,0,0,0⟩,⟨2181038210,0x7f01fc000fe00000,0x102040810204081,0x7e01f8000fc00000,0x7e03f8081fc04081,0,0,0⟩,⟨4362076420,0x7f0003f80,0x2850a142850a1428,0x570002b80,0x2850a145750a2ba8,1,0,1⟩,⟨34896611360,0xfe03f800000000,0x42850a142850a142,0x7a01e800000000,0x427b09ec2850a142,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 42530245095 2717911493 39812333602 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 42530245095 2717911493 39812333602 0x7fffffffffffffff 32 32 7 [(38168168675,7)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 7) = true := by decide +kernel
lemma sub_96 : SubRefute 42530245095 7 :=
  prove_submat chk_96 (ball_cons sub_49 (ball_nil)) ok_96
def inpw_97 : List W := [⟨39,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨10223616,0x3ff00000,0x701c0701c0701c,0x3e300000,0x701c073e30701c,0,0,0⟩,⟨654311424,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨41875931136,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨1090781185,0x3ff,0x290a4290a4290a4,0x35b,0x290a4290a42935b,0,0,0⟩,⟨2181562370,0xffc00ffc0000000,0x24090240902409,0xfd800fd80000000,0xfd809fd80902409,0,0,0⟩,⟨4363124740,0xffc00,0x541505415054150,0xabc00,0x5415054150abd50,0,0,0⟩,⟨34904997920,0x3ff003ff00000,0x80a0280a0280a02,0x1fd001fd00000,0x809fd809fd80a02,0,0,0⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 42540466215 2726297605 39814168610 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 42540466215 2726297605 39814168610 0xfffffffffffffff 32 32 7 [(664535079,7)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 7) = true := by decide +kernel
lemma sub_97 : SubRefute 42540466215 7 :=
  prove_submat chk_97 (ball_cons sub_35 (ball_nil)) ok_97
def inpw_98 : List W := [⟨43,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨2752,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,0,0,0⟩,⟨11272192,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨46170898432,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,1,0,1⟩,⟨1074004033,0x3ffff,0x140a05028140a050,0x35faf,0x140a050281435faf,262144,0,262144⟩,⟨2148008066,0x7fc0000007fc0000,0x844221108844221,0x7780000007780000,0x778422110f784221,4096,0,4096⟩,⟨8592032264,0x1ff000000000,0x229148a45229148a,0x175000000000,0x229157545229148a,0,0,0⟩,⟨34368129056,0x3fe00ff8000000,0x4120904824120904,0x1f6007d8000000,0x411f7047dc120904,64,0,64⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 46182173419 2157971649 44024201770 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 46182173419 2157971649 44024201770 0x7fffffffffffffff 8521760 8788065 8 [(11274987,7),(11814044363,7),(44034165353,7),(45108169386,7)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 8) = true := by decide +kernel
lemma sub_98 : SubRefute 46182173419 8 :=
  prove_submat chk_98 (ball_cons sub_25 (ball_cons sub_47 (ball_cons sub_53 (ball_cons sub_54 (ball_nil))))) ok_98
def inpw_99 : List W := [⟨43,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨2752,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,0,0,0⟩,⟨721420288,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨46170898432,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨1090519105,0x3ffff,0x140a05028140a050,0x35faf,0x140a050281435faf,0,0,0⟩,⟨2181038210,0x7fc01ff007fc0000,0x40201008040201,0x7f801fe007f80000,0x7f803fe00ff80201,0,0,0⟩,⟨8724152840,0x0,0x2a954aa552a954aa,0x0,0x2a954aa552a954aa,1,0,1⟩,⟨34896611360,0x3fe00ff8000000,0x4120904824120904,0x1f6007d8000000,0x411f7047dc120904,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 46892321515 2717911233 44174410282 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 46892321515 2717911233 44174410282 0x7fffffffffffffff 32 32 7 [(38168168675,7)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 7) = true := by decide +kernel
lemma sub_99 : SubRefute 46892321515 7 :=
  prove_submat chk_99 (ball_cons sub_49 (ball_nil)) ok_99
def inpw_100 : List W := [⟨43,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨11272192,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨721420288,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨46170898432,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨1090781185,0x3ff,0x2a0a82a0a82a0a8,0x357,0x2a0a82a0a82a357,4096,0,4096⟩,⟨2181562370,0xffc00ffc0000000,0x44110441104411,0xfb800fb80000000,0xfb811fb81104411,0,0,0⟩,⟨8726249480,0xffc00,0x509425094250942,0xaf400,0x5094250942af542,64,0,64⟩,⟨34904997920,0x3ff003ff00000,0x812048120481204,0x1fb001fb00000,0x811fb811fb81204,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 46903590955 2728394753 44175196202 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 46903590955 2728394753 44175196202 0xfffffffffffffff 8521760 8788065 8 [(732692523,7),(38177341475,7),(45812809770,7),(46903590912,7)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 8) = true := by decide +kernel
lemma sub_100 : SubRefute 46903590955 8 :=
  prove_submat chk_100 (ball_cons sub_39 (ball_cons sub_50 (ball_cons sub_56 (ball_cons sub_59 (ball_nil))))) ok_100
def inpw_101 : List W := [⟨2752,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨11272192,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨721420288,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨46170898432,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,1,0,1⟩,⟨1090781248,0xff,0x2a2a2a2a2a2a2a2a,0xd5,0x2a2a2a2a2a2a2ad5,0,0,0⟩,⟨2181562496,0xff00ff000000ff00,0x404040404040404,0xfb00fb000000fb00,0xfb04fb040404fb04,0,0,0⟩,⟨8726249984,0xff000000,0x5151515151515151,0xae000000,0x51515151ae515151,0,0,0⟩,⟨34904999936,0xff00ff00ff0000,0x8080808080808080,0x7f007f007f0000,0x807f807f807f8080,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 46903593664 2728396992 44175196672 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 46903593664 2728396992 44175196672 0xffffffffffffffff 32 32 7 [(732695232,7)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 7) = true := by decide +kernel
lemma sub_101 : SubRefute 46903593664 7 :=
  prove_submat chk_101 (ball_cons sub_40 (ball_nil)) ok_101
def inpw_102 : List W := [⟨45,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨2880,0x1ffffffc0000,0x100804020100804,0x1fbfdfec0000,0x1009fbfdfec0804,0,0,0⟩,⟨11796480,0x7fffe00000000000,0x6030180c0603018,0x79fce00000000000,0x79fce180c0603018,0,0,0⟩,⟨48318382080,0x0,0x783c1e0f0783c1e0,0x0,0x783c1e0f0783c1e0,1,0,1⟩,⟨1074004033,0x7fc01ff,0xa05028140a05028,0x75c01d7,0xa050281475c51d7,0,0,0⟩,⟨4296016132,0xff803fe00,0x140a05028140a050,0xd78035e00,0x140a050d79435e50,0,0,0⟩,⟨8592032264,0x3fe00000000000,0x2150a8542a150a85,0x2f400000000000,0x216f48542a150a85,0,0,0⟩,⟨34368129056,0x7fc01ff000000000,0x40a05028140a0502,0x3f400fd000000000,0x3f604fd8140a0502,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 48330181485 10488133 48319693352 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 48330181485 10488133 48319693352 0x7fffffffffffffff 32 32 7 [(11799405,7)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 7) = true := by decide +kernel
lemma sub_102 : SubRefute 48330181485 7 :=
  prove_submat chk_102 (ball_cons sub_27 (ball_nil)) ok_102
def inpw_103 : List W := [⟨46,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨2944,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,0,0,0⟩,⟨12058624,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨49392123904,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,1,0,1⟩,⟨2148008066,0x7fc000000003fe00,0x442211088442211,0x7b8000000003dc00,0x7b8221108847dc11,262144,0,262144⟩,⟨4296016132,0x7fc01ff,0x180c06030180c060,0x67c019f,0x180c0603067cc19f,4096,0,4096⟩,⟨8592032264,0x1ff000000000,0x229148a45229148a,0x175000000000,0x229157545229148a,0,0,0⟩,⟨34368129056,0x3fe00ff8000000,0x4120904824120904,0x1f6007d8000000,0x411f7047dc120904,64,0,64⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 49404185518 2157971844 47246213674 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 49404185518 2157971844 47246213674 0x7fffffffffffffff 8521760 8788065 8 [(12061614,7),(15036056462,7),(45108169386,7),(47256177452,7)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 8) = true := by decide +kernel
lemma sub_103 : SubRefute 49404185518 8 :=
  prove_submat chk_103 (ball_cons sub_28 (ball_cons sub_48 (ball_cons sub_54 (ball_cons sub_60 (ball_nil))))) ok_103
def inpw_104 : List W := [⟨46,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨2944,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,0,0,0⟩,⟨771751936,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨49392123904,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2181038210,0x7fc01ff00003fe00,0x40201008040201,0x7f801fe00003fc00,0x7f803fe00807fc01,0,0,0⟩,⟨4362076420,0x7fc01ff,0x140a05028140a050,0x6bc01af,0x140a050286bca1af,0,0,0⟩,⟨8724152840,0x0,0x2a954aa552a954aa,0x0,0x2a954aa552a954aa,1,0,1⟩,⟨34896611360,0x3fe00ff8000000,0x4120904824120904,0x1f6007d8000000,0x411f7047dc120904,0,0,0⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 50163878830 2717911428 47445967402 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 50163878830 2717911428 47445967402 0x7fffffffffffffff 32 32 7 [(41439725990,7)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 7) = true := by decide +kernel
lemma sub_104 : SubRefute 50163878830 7 :=
  prove_submat chk_104 (ball_cons sub_51 (ball_nil)) ok_104
def inpw_105 : List W := [⟨46,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨12058624,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨771751936,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨49392123904,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨2181562370,0xffc00ffc0000000,0x24090240902409,0xfd800fd80000000,0xfd809fd80902409,0,0,0⟩,⟨4363124740,0x3ff,0x2c0b02c0b02c0b0,0x34f,0x2c0b02c0b02c34f,4096,0,4096⟩,⟨8726249480,0xffc00,0x509425094250942,0xaf400,0x5094250942af542,64,0,64⟩,⟨34904997920,0x3ff003ff00000,0x812048120481204,0x1fb001fb00000,0x811fb811fb81204,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 50175934510 2728394756 47447539754 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 50175934510 2728394756 47447539754 0xfffffffffffffff 8521760 8788065 8 [(783810606,7),(41449685030,7),(45812809770,7),(50175934464,7)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 8) = true := by decide +kernel
lemma sub_105 : SubRefute 50175934510 8 :=
  prove_submat chk_105 (ball_cons sub_42 (ball_cons sub_52 (ball_cons sub_56 (ball_cons sub_62 (ball_nil))))) ok_105
def inpw_106 : List W := [⟨2944,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨12058624,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨771751936,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨49392123904,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,1,0,1⟩,⟨2181562496,0xff00ff00000000ff,0x202020202020202,0xfd00fd00000000fd,0xfd02fd02020202fd,0,0,0⟩,⟨4363124992,0xff00,0x2c2c2c2c2c2c2c2c,0xd300,0x2c2c2c2c2c2cd32c,0,0,0⟩,⟨8726249984,0xff000000,0x5151515151515151,0xae000000,0x51515151ae515151,0,0,0⟩,⟨34904999936,0xff00ff00ff0000,0x8080808080808080,0x7f007f007f0000,0x807f807f807f8080,0,0,0⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 50175937408 2728397184 47447540224 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 50175937408 2728397184 47447540224 0xffffffffffffffff 32 32 7 [(783813504,7)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 7) = true := by decide +kernel
lemma sub_106 : SubRefute 50175937408 7 :=
  prove_submat chk_106 (ball_cons sub_43 (ball_nil)) ok_106
def inpw_107 : List W := [⟨58,0x0,0x3c0f03c0f03c0f,0x0,0x3c0f03c0f03c0f,0,0,0⟩,⟨3712,0x3fffffff,0x40100401004010,0x3effbfef,0x4010043effbfef,0,0,0⟩,⟨973078528,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨62277025792,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2181038210,0xffc00ffc00003ff,0x4010040100401,0xff800ff800003fe,0xff801ff801007fe,0,0,0⟩,⟨8724152840,0x0,0x2c8b22c8b22c8b2,0x0,0x2c8b22c8b22c8b2,1,0,1⟩,⟨17448305680,0xffc00,0x511445114451144,0xaec00,0x5114451144aed44,0,0,0⟩,⟨34896611360,0x3ff003ff00000,0x822088220882208,0x1f7001f700000,0x821f7821f782208,0,0,0⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 63250108090 2717912192 60532195898 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0xfffffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 63250108090 2717912192 60532195898 0xfffffffffffffff 32 32 5 [(54525955250,5)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 5) = true := by decide +kernel
lemma sub_107 : SubRefute 63250108090 5 :=
  prove_submat chk_107 (ball_cons sub_63 (ball_nil)) ok_107
def inpw_108 : List W := [⟨3712,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨237568,0x0,0x781e0781e0781e,0x0,0x781e0781e0781e,0,0,0⟩,⟨973078528,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨62277025792,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2181046400,0xffc00ffc00003ff,0x8020080200802,0xff400ff400003fd,0xff402ff40200bfd,0,0,0⟩,⟨8724185600,0x0,0x294a5294a5294a5,0x0,0x294a5294a5294a5,1,0,1⟩,⟨17448371200,0xffc00,0x521485214852148,0xadc00,0x5214852148add48,0,0,0⟩,⟨34896742400,0x3ff003ff00000,0x842108421084210,0x1ef001ef00000,0x841ef841ef84210,0,0,0⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 63250345600 2717912192 60532433408 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0xfffffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 63250345600 2717912192 60532433408 0xfffffffffffffff 32 32 5 [(54526160000,5)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 5) = true := by decide +kernel
lemma sub_108 : SubRefute 63250345600 5 :=
  prove_submat chk_108 (ball_cons sub_64 (ball_nil)) ok_108
def inpw_109 : List W := [⟨3712,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨15204352,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨973078528,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨62277025792,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,1,0,1⟩,⟨2181562496,0xff00ff00000000ff,0x202020202020202,0xfd00fd00000000fd,0xfd02fd02020202fd,0,0,0⟩,⟨8726249984,0xff000000,0x2929292929292929,0xd6000000,0x29292929d6292929,0,0,0⟩,⟨17452499968,0xff00,0x5454545454545454,0xab00,0x545454545454ab54,0,0,0⟩,⟨34904999936,0xff00ff00ff0000,0x8080808080808080,0x7f007f007f0000,0x807f807f807f8080,0,0,0⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 63265312384 2728397952 60536914432 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 63265312384 2728397952 60536914432 0xffffffffffffffff 32 32 7 [(988286592,7)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 7) = true := by decide +kernel
lemma sub_109 : SubRefute 63265312384 7 :=
  prove_submat chk_109 (ball_cons sub_46 (ball_nil)) ok_109
def inpw_110 : List W := [⟨11,0xfff,0x3003003003003003,0xffc,0x3003003003003ffc,0,0,0⟩,⟨704,0xffffff000,0x4004004004004004,0xffbffb000,0x4004004ffbffb004,0,0,0⟩,⟨45056,0x0,0x38038038038038038,0x0,0x38038038038038038,1,0,1⟩,⟨2883584,0xfff000000000,0xc00c00c00c00c00c0,0xf3f000000000,0xc00c0f3f0c00c00c0,0,0,0⟩,⟨184549376,0xfff000000000000,0x300300300300300300,0xcff000000000000,0x300cff300300300300,0,0,0⟩,⟨11811160064,0xfff000000000000000,0xc00c00c00c00c00c00,0x3ff000000000000000,0x3ffc00c00c00c00c00,1,0,1⟩,⟨1090785345,0xffffff,0x548548548548548548,0xab7ab7,0x548548548548ab7ab7,0,0,0⟩,⟨2181570690,0xffffff000fff000000,0x91091091091091091,0xf6ef6e000f6e000000,0xf6ef6e091f6e091091,0,0,0⟩,⟨8726282760,0xfff000000000,0xa26a26a26a26a26a26,0x5d9000000000,0xa26a265d9a26a26a26,0,0,0⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 11998638795 2183135425 9815503370 0xffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0xffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 11998638795 2183135425 9815503370 0xffffffffffffffffff 32 32 7 [(187433675,7)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 7) = true := by decide +kernel
lemma sub_110 : SubRefute 11998638795 7 :=
  prove_submat chk_110 (ball_cons sub_31 (ball_nil)) ok_110
def inpw_111 : List W := [⟨14,0xfff,0x3003003003003003,0xffc,0x3003003003003ffc,0,0,0⟩,⟨896,0xffffff000,0x4004004004004004,0xffbffb000,0x4004004ffbffb004,0,0,0⟩,⟨57344,0x0,0x38038038038038038,0x0,0x38038038038038038,1,0,1⟩,⟨3670016,0xfff000000000,0xc00c00c00c00c00c0,0xf3f000000000,0xc00c0f3f0c00c00c0,0,0,0⟩,⟨234881024,0xfff000000000000,0x300300300300300300,0xcff000000000000,0x300cff300300300300,0,0,0⟩,⟨15032385536,0xfff000000000000000,0xc00c00c00c00c00c00,0x3ff000000000000000,0x3ffc00c00c00c00c00,1,0,1⟩,⟨2181570690,0xffffff000000fff000,0x49049049049049049,0xfb6fb6000000fb6000,0xfb6fb6049049fb6049,0,0,0⟩,⟨4363141380,0xfff000fff,0x590590590590590590,0xa6f000a6f,0x590590590a6f590a6f,0,0,0⟩,⟨8726282760,0xfff000000000,0xa26a26a26a26a26a26,0x5d9000000000,0xa26a265d9a26a26a26,0,0,0⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 15270994830 2183135620 13087859210 0xffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0xffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 15270994830 2183135620 13087859210 0xffffffffffffffffff 32 32 7 [(238551950,7)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 7) = true := by decide +kernel
lemma sub_111 : SubRefute 15270994830 7 :=
  prove_submat chk_111 (ball_cons sub_32 (ball_nil)) ok_111
def inpw_112 : List W := [⟨42,0x0,0x1c0380700e01c03807,0x0,0x1c0380700e01c03807,0,0,0⟩,⟨2688,0x3fffff,0x200400801002004008,0x3fbff7,0x2004008010023fbff7,0,0,0⟩,⟨172032,0x0,0x1c0380700e01c038070,0x0,0x1c0380700e01c038070,1,0,1⟩,⟨11010048,0xfffffc00000,0x2004008010020040080,0xeffdfc00000,0x20040080effdfc40080,0,0,0⟩,⟨704643072,0x3fffff00000000000,0x4008010020040080100,0x37feff00000000000,0x4037feff20040080100,1,0,1⟩,⟨45097156608,0x1ffc0000000000000000,0x180300600c0180300600,0x7fc0000000000000000,0x7ff00600c0180300600,0,0,0⟩,⟨2181570690,0x1ffc007ff000000007ff,0x2444889112224448891,0x1db80076e0000000076e,0x1db848f6e12224448f6e,0,0,0⟩,⟨8726282760,0x1ffc00000,0xca99532a654ca99532a,0x135400000,0xca99532a6553559532a,0,0,0⟩,⟨34905131040,0x3ff800ffe003ff800,0x11122244488911222444,0x1dd800776001dd800,0x1111ddc44777111ddc44,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 45812984490 2728396928 43084587562 0x1fffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0x1fffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 45812984490 2728396928 43084587562 0x1fffffffffffffffffff 32 32 7 [(45108169386,7)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 7) = true := by decide +kernel
lemma sub_112 : SubRefute 45812984490 7 :=
  prove_submat chk_112 (ball_cons sub_54 (ball_nil)) ok_112
def inpw_113 : List W := [⟨43,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0,0,0⟩,⟨2752,0xfffffffff000,0x8008008008008008008008,0xff7ff7ff7000,0x8008008008ff7ff7ff7008,0,0,0⟩,⟨176128,0x0,0xf00f00f00f00f00f00f00f0,0x0,0xf00f00f00f00f00f00f00f0,0,0,0⟩,⟨11272192,0xffffff000000000000,0x300300300300300300300300,0xcffcff000000000000,0x300300cffcff300300300300,0,0,0⟩,⟨721420288,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,0,0,0⟩,⟨17043521,0xffffff,0x510510510510510510510510,0xaefaef,0x510510510510510510aefaef,0,0,0⟩,⟨34087042,0xfff000000000fff000000,0x221221221221221221221221,0xdde000000000dde000000,0x221dde221221221dde221221,1,0,1⟩,⟨136348168,0xfff000000000000,0x84a84a84a84a84a84a84a84a,0x7b5000000000000,0x84a84a84a7b584a84a84a84a,0,0,0⟩,⟨545392672,0xfff000fff000fff000000000,0x84084084084084084084084,0xf7b000f7b000f7b000000000,0xf7b084f7b084f7b084084084,0,0,0⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 732871403 580913345 151958058 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 732871403 580913345 151958058 0xffffffffffffffffffffffff 32 32 8 [(698784361,8)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 8) = true := by decide +kernel
lemma sub_113 : SubRefute 732871403 8 :=
  prove_submat chk_113 (ball_cons sub_70 (ball_nil)) ok_113
def inpw_114 : List W := [⟨45,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0,0,0⟩,⟨2880,0xfffffffff000000,0x4004004004004004004004,0xffbffbffb000000,0x4004004ffbffbffb004004,0,0,0⟩,⟨184320,0x0,0x78078078078078078078078,0x0,0x78078078078078078078078,0,0,0⟩,⟨11796480,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨754974720,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0,0,0⟩,⟨17043521,0xfff000fff,0x288288288288288288288288,0xd77000d77,0x288288288288288d77288d77,0,0,0⟩,⟨68174084,0xfff000fff000,0x510510510510510510510510,0xaef000aef000,0x510510510510aef510aef510,1,0,1⟩,⟨136348168,0xfff000000000000000,0x825825825825825825825825,0x7da000000000000000,0x8258257da825825825825825,0,0,0⟩,⟨545392672,0xffffff000fff000000000000,0x42042042042042042042042,0xfbdfbd000fbd000000000000,0xfbdfbd042fbd042042042042,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 766958445 547359045 219599400 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 766958445 547359045 219599400 0xffffffffffffffffffffffff 32 32 8 [(698784361,8)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 8) = true := by decide +kernel
lemma sub_114 : SubRefute 766958445 8 :=
  prove_submat chk_114 (ball_cons sub_70 (ball_nil)) ok_114
def inpw_115 : List W := [⟨46,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,0,0,0⟩,⟨2944,0xfffffffff000,0x8008008008008008008008,0xff7ff7ff7000,0x8008008008ff7ff7ff7008,0,0,0⟩,⟨188416,0x0,0xf00f00f00f00f00f00f00f0,0x0,0xf00f00f00f00f00f00f00f0,0,0,0⟩,⟨12058624,0xffffff000000000000,0x300300300300300300300300,0xcffcff000000000000,0x300300cffcff300300300300,0,0,0⟩,⟨771751936,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,0,0,0⟩,⟨34087042,0xfff000000000000fff000,0x111111111111111111111111,0xeee000000000000eee000,0x111eee111111111111eee111,1,0,1⟩,⟨68174084,0xfff000fff,0x620620620620620620620620,0x9df0009df,0x6206206206206209df6209df,0,0,0⟩,⟨136348168,0xfff000000000000,0x84a84a84a84a84a84a84a84a,0x7b5000000000000,0x84a84a84a7b584a84a84a84a,0,0,0⟩,⟨545392672,0xfff000fff000fff000000000,0x84084084084084084084084,0xf7b000f7b000f7b000000000,0xf7b084f7b084f7b084084084,0,0,0⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 784001966 580913540 203088426 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 784001966 580913540 203088426 0xffffffffffffffffffffffff 32 32 8 [(749914924,8)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 8) = true := by decide +kernel
lemma sub_115 : SubRefute 784001966 8 :=
  prove_submat chk_115 (ball_cons sub_71 (ball_nil)) ok_115
def inpw_116 : List W := [⟨47,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨3008,0xffffffffff00000,0x200802008020080200802008,0xfdff7fdff700000,0x200802008fdff7fdff702008,0,0,0⟩,⟨12320768,0xfffff000000000000000,0x1c0701c0701c0701c0701c070,0xe3f8f000000000000000,0x1c070e3f8f1c0701c0701c070,0,0,0⟩,⟨788529152,0xfffff00000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc7f00000000000000000000,0x1fc7fe0380e0380e0380e0380,1,0,1⟩,⟨17039425,0x3ff003ff,0x2409024090240902409024090,0x36f0036f,0x2409024090240902436f2436f,0,0,0⟩,⟨34078850,0x3ff0000000000ffc0000000,0x842108421084210842108421,0x3de0000000000f780000000,0x87de0842108421f782108421,0,0,0⟩,⟨68157700,0x3ff00000ffc00,0x5014050140501405014050140,0x2bf00000afc00,0x5014050140502bf50140afd40,0,0,0⟩,⟨136315400,0x3ff000000000000000,0x82a0a82a0a82a0a82a0a82a0a,0x1f5000000000000000,0x82a0a829f582a0a82a0a82a0a,0,0,0⟩,⟨545261600,0xffc00ffc00ffc000000000000,0x100401004010040100401004,0xfec00fec00fec000000000000,0xfec04fec04fec040100401004,0,0,0⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 800852975 580913605 219939370 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 800852975 580913605 219939370 0xfffffffffffffffffffffffff 32 32 8 [(12323823,8)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 8) = true := by decide +kernel
lemma sub_116 : SubRefute 800852975 8 :=
  prove_submat chk_116 (ball_cons sub_69 (ball_nil)) ok_116
def inpw_117 : List W := [⟨59,0x7ff,0xf01e03c0780f01e03c0780f,0x7f0,0xf01e03c0780f01e03c07ff0,0,0,0⟩,⟨3776,0x7ffffffffff800,0x100200400801002004008010,0x7effdffbff7800,0x10020040087effdffbff7810,0,0,0⟩,⟨15466496,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨989855744,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨17039425,0x3fffff,0x1202404809012024048090120,0x36fedf,0x120240480901202404836fedf,0,0,0⟩,⟨34078850,0xffe00000000001ffc00000,0x410821042084108210420841,0xf7c00000000001ef800000,0x41f7c10420841083ef820841,0,0,0⟩,⟨136315400,0x3ff80000000000000,0x2124248490921242484909212,0x2f680000000000000,0x21242484af6a1242484909212,0,0,0⟩,⟨272630800,0xffe00000000,0x4849092124248490921242484,0x6f600000000,0x484909212424846f721242484,0,0,0⟩,⟨545261600,0x7ff001ffc007ff00000000000,0x80100200400801002004008,0x7f7001fdc007f700000000000,0x7f7011fdc047f701002004008,1,0,1⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 1005326075 580914369 424411706 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 1005326075 580914369 424411706 0x7ffffffffffffffffffffffff 32 32 8 [(460064475,8)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 8) = true := by decide +kernel
lemma sub_117 : SubRefute 1005326075 8 :=
  prove_submat chk_117 (ball_cons sub_85 (ball_nil)) ok_117
def inpw_118 : List W := [⟨62,0x7ff,0xf01e03c0780f01e03c0780f,0x7f0,0xf01e03c0780f01e03c07ff0,0,0,0⟩,⟨3968,0x7ffffffffff800,0x100200400801002004008010,0x7effdffbff7800,0x10020040087effdffbff7810,0,0,0⟩,⟨16252928,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨1040187392,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨34078850,0xffe00000000000003ff800,0x210420841082104208410821,0xfbc00000000000003ef000,0x21fbc08410821042087ef021,0,0,0⟩,⟨68157700,0x1ffc007ff,0x140280500a0140280500a0140,0x1afc006bf,0x140280500a0140281afca06bf,0,0,0⟩,⟨136315400,0x3ff80000000000000,0x2124248490921242484909212,0x2f680000000000000,0x21242484af6a1242484909212,0,0,0⟩,⟨272630800,0xffe00000000,0x4849092124248490921242484,0x6f600000000,0x484909212424846f721242484,0,0,0⟩,⟨545261600,0x7ff001ffc007ff00000000000,0x80100200400801002004008,0x7f7001fdc007f700000000000,0x7f7011fdc047f701002004008,1,0,1⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 1056444350 580914564 475529786 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 1056444350 580914564 475529786 0x7ffffffffffffffffffffffff 32 32 8 [(511182750,8)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 8) = true := by decide +kernel
lemma sub_118 : SubRefute 1056444350 8 :=
  prove_submat chk_118 (ball_cons sub_86 (ball_nil)) ok_118
def inpw_119 : List W := [⟨39,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,0,0,0⟩,⟨2496,0xffffffffff00000,0x0,0xffffffffff00000,0xffffffffff00000,0,0,0⟩,⟨10223616,0x3ff000000000000000,0x701c0701c0701c0701c0701c,0x3e3000000000000000,0x701c073e30701c0701c0701c,0,0,0⟩,⟨654311424,0x3ffffc00000000000000000,0x1806018060180601806018060,0x39fe7c00000000000000000,0x1839fe7c60180601806018060,0,0,0⟩,⟨41875931136,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0,0,0⟩,⟨1090781249,0x3ff003ff,0x290a4290a4290a4290a4290a4,0x35b0035b,0x290a4290a4290a42935b2935b,0,0,0⟩,⟨2181562498,0xffc00ffc0000000ffc0000000,0x240902409024090240902409,0xfd800fd80000000fd80000000,0xfd809fd80902409fd80902409,0,0,0⟩,⟨4363124996,0x3ff00000ffc00,0x5415054150541505415054150,0x2af00000abc00,0x5415054150542af54150abd50,1,0,1⟩,⟨34904999968,0x3ff003ffffc000000000000,0x80a0280a0280a0280a0280a02,0x1fd001fd7f4000000000000,0x809fd809fd7f60280a0280a02,0,0,0⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 42540468711 2726300101 39814168610 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 42540468711 2726300101 39814168610 0xfffffffffffffffffffffffff 32 32 8 [(38177343715,8)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 8) = true := by decide +kernel
lemma sub_119 : SubRefute 42540468711 8 :=
  prove_submat chk_119 (ball_cons sub_78 (ball_nil)) ok_119
def inpw_120 : List W := [⟨43,0x7ff,0x700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c03ff8,0,0,0⟩,⟨2752,0xffffffff800,0x80100200400801002004008,0xfeffdffb800,0x801002004008feffdffb808,0,0,0⟩,⟨11272192,0x3fffff00000000000,0x300600c0180300600c018030,0x3e7fcf00000000000,0x300600c3e7fcf0600c018030,0,0,0⟩,⟨721420288,0xfffffc0000000000000000,0xc0180300600c0180300600c0,0xe7fcfc0000000000000000,0xc0e7fcfc600c0180300600c0,1,0,1⟩,⟨46170898432,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,⟨1090781249,0x3fffff,0x1502a0540a81502a0540a8150,0x357eaf,0x1502a0540a81502a054357eaf,0,0,0⟩,⟨2181562498,0x7ff001ffc00000001ffc00000,0x210420841082104208410821,0x7de001f7800000001f7800000,0x7de043f7810821043f7810821,0,0,0⟩,⟨8726249992,0x7ff00000000000,0x28a514a294528a514a294528a,0x57500000000000,0x28a514a2945575514a294528a,0,0,0⟩,⟨34904999968,0xffe003ff800ffe00000000,0x4048090120240480901202404,0x7f6001fd8007f600000000,0x4047f7011fdc047f701202404,0,0,0⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 46903593707 2728396993 44175196714 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 46903593707 2728396993 44175196714 0x7ffffffffffffffffffffffff 32 32 9 [(46182173419,9)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 9) = true := by decide +kernel
lemma sub_120 : SubRefute 46903593707 9 :=
  prove_submat chk_120 (ball_cons sub_98 (ball_nil)) ok_120
def inpw_121 : List W := [⟨2752,0xfffffffff,0x1001001001001001001001,0xffeffeffe,0x1001001001001ffeffeffe,0,0,0⟩,⟨176128,0x0,0x1e01e01e01e01e01e01e01e,0x0,0x1e01e01e01e01e01e01e01e,0,0,0⟩,⟨11272192,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨721420288,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨46170898432,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,1,0,1⟩,⟨1090785344,0xfff,0x2a22a22a22a22a22a22a22a2,0xd5d,0x2a22a22a22a22a22a22a2d5d,0,0,0⟩,⟨2181570688,0xfff000fff000000000fff000,0x44044044044044044044044,0xfbb000fbb000000000fbb000,0xfbb044fbb044044044fbb044,0,0,0⟩,⟨8726282752,0xfff000000000,0x509509509509509509509509,0xaf6000000000,0x509509509509af6509509509,0,0,0⟩,⟨34905131008,0xfff000fff000fff000000,0x810810810810810810810810,0x7ef0007ef0007ef000000,0x8107ef8107ef8107ef810810,0,0,0⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 46903769792 2728396992 44175372800 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 46903769792 2728396992 44175372800 0xffffffffffffffffffffffff 32 32 8 [(732871360,8)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 8) = true := by decide +kernel
lemma sub_121 : SubRefute 46903769792 8 :=
  prove_submat chk_121 (ball_cons sub_89 (ball_nil)) ok_121
def inpw_122 : List W := [⟨45,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0,0,0⟩,⟨2880,0xfffffffff000000,0x4004004004004004004004,0xffbffbffb000000,0x4004004ffbffbffb004004,0,0,0⟩,⟨11796480,0xffffff000000000000000,0x18018018018018018018018,0xfe7fe7000000000000000,0x18fe7fe7018018018018018,0,0,0⟩,⟨754974720,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e0,0xf1f000000000000000000000,0xf1f0e00e00e00e00e00e00e0,0,0,0⟩,⟨48318382080,0x0,0xf00f00f00f00f00f00f00f00,0x0,0xf00f00f00f00f00f00f00f00,0,0,0⟩,⟨1090781249,0xfff000fff,0x128128128128128128128128,0xed7000ed7,0x128128128128128ed7128ed7,0,0,0⟩,⟨4363124996,0xfff000fff000,0x250250250250250250250250,0xdaf000daf000,0x250250250250daf250daf250,1,0,1⟩,⟨8726249992,0xfff000000000000000,0x485485485485485485485485,0xb7a000000000000000,0x485485b7a485485485485485,0,0,0⟩,⟨34904999968,0xffffff000fff000000000000,0x802802802802802802802802,0x7fd7fd0007fd000000000000,0x7fd7fd8027fd802802802802,0,0,0⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 49085156205 547359045 48537797160 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 49085156205 547359045 48537797160 0xffffffffffffffffffffffff 32 32 8 [(44722031209,8)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 8) = true := by decide +kernel
lemma sub_122 : SubRefute 49085156205 8 :=
  prove_submat chk_122 (ball_cons sub_80 (ball_nil)) ok_122
def inpw_123 : List W := [⟨46,0x7ff,0x700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c03ff8,0,0,0⟩,⟨2944,0xffffffff800,0x80100200400801002004008,0xfeffdffb800,0x801002004008feffdffb808,0,0,0⟩,⟨12058624,0x3fffff00000000000,0x300600c0180300600c018030,0x3e7fcf00000000000,0x300600c3e7fcf0600c018030,0,0,0⟩,⟨771751936,0xfffffc0000000000000000,0xc0180300600c0180300600c0,0xe7fcfc0000000000000000,0xc0e7fcfc600c0180300600c0,1,0,1⟩,⟨49392123904,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,⟨2181562498,0x7ff001ffc00000000003ff800,0x110220440881102204408811,0x7ee001fb800000000003f7000,0x7ee023fb808811022047f7011,0,0,0⟩,⟨4363124996,0x1ffc007ff,0x1602c0580b01602c0580b0160,0x1a7c0069f,0x1602c0580b01602c1a7cb069f,0,0,0⟩,⟨8726249992,0x7ff00000000000,0x28a514a294528a514a294528a,0x57500000000000,0x28a514a2945575514a294528a,0,0,0⟩,⟨34904999968,0xffe003ff800ffe00000000,0x4048090120240480901202404,0x7f6001fd8007f600000000,0x4047f7011fdc047f701202404,0,0,0⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 50175937454 2728397188 47447540266 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 50175937454 2728397188 47447540266 0x7ffffffffffffffffffffffff 32 32 9 [(49404185518,9)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 9) = true := by decide +kernel
lemma sub_123 : SubRefute 50175937454 9 :=
  prove_submat chk_123 (ball_cons sub_103 (ball_nil)) ok_123
def inpw_124 : List W := [⟨2944,0xfffffffff,0x1001001001001001001001,0xffeffeffe,0x1001001001001ffeffeffe,0,0,0⟩,⟨188416,0x0,0x1e01e01e01e01e01e01e01e,0x0,0x1e01e01e01e01e01e01e01e,0,0,0⟩,⟨12058624,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨771751936,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨49392123904,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,1,0,1⟩,⟨2181570688,0xfff000fff000000000000fff,0x22022022022022022022022,0xfdd000fdd000000000000fdd,0xfdd022fdd022022022022fdd,0,0,0⟩,⟨4363141376,0xfff000,0x2c42c42c42c42c42c42c42c4,0xd3b000,0x2c42c42c42c42c42c4d3b2c4,0,0,0⟩,⟨8726282752,0xfff000000000,0x509509509509509509509509,0xaf6000000000,0x509509509509af6509509509,0,0,0⟩,⟨34905131008,0xfff000fff000fff000000,0x810810810810810810810810,0x7ef0007ef0007ef000000,0x8107ef8107ef8107ef810810,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 50176125824 2728397184 47447728640 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 50176125824 2728397184 47447728640 0xffffffffffffffffffffffff 32 32 8 [(784001920,8)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 8) = true := by decide +kernel
lemma sub_124 : SubRefute 50176125824 8 :=
  prove_submat chk_124 (ball_cons sub_91 (ball_nil)) ok_124
def inpw_125 : List W := [⟨47,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0,0,0⟩,⟨3008,0x3ffffffffffc00000,0x80100200400801002004008,0x3fbff7feffdc00000,0x8010023fbff7feffdc04008,0,0,0⟩,⟨12320768,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0,0,0⟩,⟨50465865728,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,4096,0,4096⟩,⟨1074004033,0x1ffc007ff,0x901202404809012024048090,0x1dbc0076f,0x9012024048090121dbc4876f,64,0,64⟩,⟨2148008066,0x7ff00000000000ffe00000000,0x210420841082104208410821,0x7de00000000000fbc00000000,0x7de04208410821fbc08410821,262144,0,262144⟩,⟨4296016132,0x7ff000003ff800,0x140280500a0140280500a0140,0x6bf0000035f800,0x140280500a06bf2805035f940,1,0,1⟩,⟨8592032264,0x1ffc0000000000000000,0x20a4148290520a4148290520a,0x17d40000000000000000,0x20a4157d50520a4148290520a,0,0,0⟩,⟨34368129056,0xffe003ff80000000000000,0x4048090120240480901202404,0x7f6001fd80000000000000,0x4047f7011fdc0480901202404,0,0,0⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 50478189551 2157971909 48320217642 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 50478189551 2157971909 48320217642 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(46182173419,9),(49404185518,9),(12323823,8),(48330181485,8)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 9) = true := by decide +kernel
lemma sub_125 : SubRefute 50478189551 9 :=
  prove_submat chk_125 (ball_cons sub_98 (ball_cons sub_103 (ball_cons sub_69 (ball_cons sub_102 (ball_nil))))) ok_125
def inpw_126 : List W := [⟨47,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0,0,0⟩,⟨3008,0x3ffffffffffc00000,0x80100200400801002004008,0x3fbff7feffdc00000,0x8010023fbff7feffdc04008,0,0,0⟩,⟨788529152,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0,0,0⟩,⟨50465865728,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0,0,0⟩,⟨1090519105,0x1ffc007ff,0x901202404809012024048090,0x1dbc0076f,0x9012024048090121dbc4876f,0,0,0⟩,⟨2181038210,0x7ff001ffc00000ffe00000000,0x10020040080100200400801,0x7fe001ff800000ffc00000000,0x7fe003ff800801ffc00400801,0,0,0⟩,⟨4362076420,0x7ff000003ff800,0x1202404809012024048090120,0x6df0000036f800,0x120240480906df2404836f920,0,0,0⟩,⟨8724152840,0x0,0x24a4949292524a4949292524a,0x0,0x24a4949292524a4949292524a,1,0,1⟩,⟨34896611360,0xffe003ff80000000000000,0x4048090120240480901202404,0x7f6001fd80000000000000,0x4047f7011fdc0480901202404,0,0,0⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 51254397935 2717911493 48536486442 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 51254397935 2717911493 48536486442 0x7ffffffffffffffffffffffff 32 32 8 [(42530245095,8)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 8) = true := by decide +kernel
lemma sub_126 : SubRefute 51254397935 8 :=
  prove_submat chk_126 (ball_cons sub_96 (ball_nil)) ok_126
def inpw_127 : List W := [⟨47,0x3ffffff,0x1c00e007003801c00e007,0x3ff1ff8,0x1c00e007003801fff1ff8,0,0,0⟩,⟨12320768,0xffffffc000000,0xe007003801c00e0070038,0xfe3ff1c000000,0xe0070038fe3ff1c070038,0,0,0⟩,⟨788529152,0x3ffffff0000000000000,0x7003801c00e007003801c0,0x3c7fe3f0000000000000,0x703c7fe3f0e007003801c0,0,0,0⟩,⟨50465865728,0x7ffc0000000000000000000,0x7803c01e00f007803c01e00,0x7fc0000000000000000000,0x7ffc01e00f007803c01e00,4096,0,4096⟩,⟨1090781185,0x1fff,0x9204902481240920490248,0x1db7,0x9204902481240920491db7,64,0,64⟩,⟨2181562370,0x7ffc001fff0000000000000,0x440220110088044022011,0x7fb8001fee0000000000000,0x7fb8023fee0088044022011,0,0,0⟩,⟨4363124740,0x3ffe000,0x12809404a025012809404a0,0x36be000,0x12809404a025012836be4a0,1,0,1⟩,⟨8726249480,0x7ffc000000,0x24092049024812409204902,0x5bf4000000,0x24092049024815bf5204902,262144,0,262144⟩,⟨34904997920,0x3ffe000fff8000000000,0x40120090048024012009004,0x1ff60007fd8000000000,0x4011ff70047fdc012009004,0,0,0⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 51266715695 2728394757 48538320938 0x7ffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 51266715695 2728394757 48538320938 0x7ffffffffffffffffffffff 8521760 8788000 9 [(46903590955,9),(50175934510,9),(800849967,8),(42540466215,8)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 9) = true := by decide +kernel
lemma sub_127 : SubRefute 51266715695 9 :=
  prove_submat chk_127 (ball_cons sub_100 (ball_cons sub_105 (ball_cons sub_72 (ball_cons sub_97 (ball_nil))))) ok_127
def inpw_128 : List W := [⟨58,0x0,0x3c00f003c00f003c00f,0x0,0x3c00f003c00f003c00f,0,0,0⟩,⟨3712,0x3ffffffffff,0x4001000400100040010,0x3fefffbffef,0x400100043fefffbffef,0,0,0⟩,⟨237568,0x0,0x7801e007801e007801e0,0x0,0x7801e007801e007801e0,1,0,1⟩,⟨973078528,0x3ffffffc0000000000,0x180060018006001800600,0x39ffe7fc0000000000,0x18039ffe7fc6001800600,0,0,0⟩,⟨62277025792,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨2181046402,0xfffc000fffc0000003fff,0x8402100840210084021,0xff78000ff780000003fde,0xff78021ff780210087fde,0,0,0⟩,⟨8724185608,0x0,0x2948a522948a522948a52,0x0,0x2948a522948a522948a52,0,0,0⟩,⟨17448371216,0xfffc000,0x521148452114845211484,0xadec000,0x52114845211484aded484,0,0,0⟩,⟨34896742432,0x3fff0003fff0000000,0x842210884221088422108,0x1ef70001ef70000000,0x8421ef78421ef78422108,0,0,0⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 63250345658 2717912192 60532433466 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 63250345658 2717912192 60532433466 0xfffffffffffffffffffff 32 32 6 [(63250108090,6)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 6) = true := by decide +kernel
lemma sub_128 : SubRefute 63250345658 6 :=
  prove_submat chk_128 (ball_cons sub_107 (ball_nil)) ok_128
def inpw_129 : List W := [⟨58,0x0,0xf00f00f00f00f00f00f00f,0x0,0xf00f00f00f00f00f00f00f,0,0,0⟩,⟨3712,0xfffffffff,0x10010010010010010010010,0xfeffeffef,0x10010010010010feffeffef,0,0,0⟩,⟨15204352,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨973078528,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨62277025792,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,1,0,1⟩,⟨2181562498,0xfff000fff000000000000fff,0x21021021021021021021021,0xfde000fde000000000000fde,0xfde021fde021021021021fde,0,0,0⟩,⟨8726249992,0xfff000000000,0x292292292292292292292292,0xd6d000000000,0x292292292292d6d292292292,0,0,0⟩,⟨17452499984,0xfff000,0x544544544544544544544544,0xabb000,0x544544544544544544abb544,0,0,0⟩,⟨34904999968,0xfff000fff000fff000000,0x808808808808808808808808,0x7f70007f70007f7000000,0x8087f78087f78087f7808808,0,0,0⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 63265312442 2728397952 60536914490 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 63265312442 2728397952 60536914490 0xffffffffffffffffffffffff 32 32 8 [(988286650,8)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 8) = true := by decide +kernel
lemma sub_129 : SubRefute 63265312442 8 :=
  prove_submat chk_129 (ball_cons sub_92 (ball_nil)) ok_129
def inpw_130 : List W := [⟨3712,0xfffffffff,0x1001001001001001001001,0xffeffeffe,0x1001001001001ffeffeffe,0,0,0⟩,⟨237568,0x0,0x1e01e01e01e01e01e01e01e,0x0,0x1e01e01e01e01e01e01e01e,0,0,0⟩,⟨15204352,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,0,0,0⟩,⟨973078528,0xffffff000000000000000,0x180180180180180180180180,0xe7fe7f000000000000000,0x180e7fe7f180180180180180,0,0,0⟩,⟨62277025792,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,1,0,1⟩,⟨2181570688,0xfff000fff000000000000fff,0x22022022022022022022022,0xfdd000fdd000000000000fdd,0xfdd022fdd022022022022fdd,0,0,0⟩,⟨8726282752,0xfff000000000,0x285285285285285285285285,0xd7a000000000,0x285285285285d7a285285285,0,0,0⟩,⟨17452565504,0xfff000,0x548548548548548548548548,0xab7000,0x548548548548548548ab7548,0,0,0⟩,⟨34905131008,0xfff000fff000fff000000,0x810810810810810810810810,0x7ef0007ef0007ef000000,0x8107ef8107ef8107ef810810,0,0,0⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 63265549952 2728397952 60537152000 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 63265549952 2728397952 60537152000 0xffffffffffffffffffffffff 32 32 8 [(988524160,8)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 8) = true := by decide +kernel
lemma sub_130 : SubRefute 63265549952 8 :=
  prove_submat chk_130 (ball_cons sub_93 (ball_nil)) ok_130
def inpw_131 : List W := [⟨15,0xffffffff,0x30003000300030003000300030003,0xfffcfffc,0x300030003000300030003fffcfffc,0,0,0⟩,⟨960,0xffffffffffff00000000,0x40004000400040004000400040004,0xfffbfffbfffb00000000,0x400040004fffbfffbfffb00040004,0,0,0⟩,⟨61440,0x0,0x780078007800780078007800780078,0x0,0x780078007800780078007800780078,0,0,0⟩,⟨3932160,0xffff00000000000000000000,0x3800380038003800380038003800380,0xfc7f00000000000000000000,0x3800380fc7f03800380038003800380,0,0,0⟩,⟨251658240,0xffff000000000000000000000000,0x1c001c001c001c001c001c001c001c00,0xe3ff000000000000000000000000,0x1c00e3ff1c001c001c001c001c001c00,0,0,0⟩,⟨16106127360,0xffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000,0x1fff0000000000000000000000000000,0x1fffe000e000e000e000e000e000e000,0,0,0⟩,⟨1090785345,0xffff0000ffff,0x24882488248824882488248824882488,0xdb770000db77,0x24882488248824882488db772488db77,0,0,0⟩,⟨2181570690,0xffffffff00000000ffff000000000000,0x1110111011101110111011101110111,0xfeeefeee00000000feee000000000000,0xfeeefeee01110111feee011101110111,0,0,0⟩,⟨4363141380,0xffff00000000ffff0000,0x4a204a204a204a204a204a204a204a20,0xb5df00000000b5df0000,0x4a204a204a20b5df4a204a20b5df4a20,1,0,1⟩,⟨8726282760,0xffff00000000000000000000,0x90469046904690469046904690469046,0x6fb900000000000000000000,0x904690466fb990469046904690469046,0,0,0⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 16361780175 2183135685 14178644490 0xffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 16361780175 2183135685 14178644490 0xffffffffffffffffffffffffffffffff 32 32 8 [(11998638795,8)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 8) = true := by decide +kernel
lemma sub_131 : SubRefute 16361780175 8 :=
  prove_submat chk_131 (ball_cons sub_110 (ball_nil)) ok_131
def inpw_132 : List W := [⟨27,0x1ffff,0x1c000e000700038001c000e0007,0x1fff8,0x1c000e000700038001c000ffff8,0,0,0⟩,⟨1728,0xffffffffffffe0000,0x200010000800040002000100008,0xfffbfffdfffee0000,0x2000100008fffbfffdfffee0008,0,0,0⟩,⟨110592,0x0,0x3c001e000f00078003c001e000f0,0x0,0x3c001e000f00078003c001e000f0,1,0,1⟩,⟨7077888,0x1ffff00000000000000000,0x1c000e000700038001c000e000700,0x1f8ff00000000000000000,0x1c000e01f8ff038001c000e000700,0,0,0⟩,⟨452984832,0x3fffe000000000000000000000,0xe000700038001c000e00070003800,0x38ffe000000000000000000000,0xe0038ffe38001c000e00070003800,0,0,0⟩,⟨28991029248,0x7fffc0000000000000000000000000,0x700038001c000e000700038001c000,0xfffc0000000000000000000000000,0xffff8001c000e000700038001c000,1,0,1⟩,⟨1090785345,0x3ffffffff,0x124409220491024881244092204910,0x36ddfb6ef,0x12440922049102488124436ddfb6ef,0,0,0⟩,⟨2181570690,0x7fffffffe000000007fffc00000000,0x8840442022101108088404420221,0x7f77bfbbc000000007f77800000000,0x7f77bfbbc02210110ff77804420221,0,0,0⟩,⟨8726282760,0x1ffff00000000000000000,0x241292094904a4825241292094904a,0x16fb500000000000000000,0x2412920956fb54825241292094904a,0,0,0⟩,⟨17452565520,0xffff8000000000000,0x492124909248492424921249092484,0x6dbd8000000000000,0x49212490924846dbdc921249092484,0,0,0⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 29451204315 2183136449 27268067866 0x7fffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 29451204315 2183136449 27268067866 0x7fffffffffffffffffffffffffffff 32 32 8 [(460064475,8)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 8) = true := by decide +kernel
lemma sub_132 : SubRefute 29451204315 8 :=
  prove_submat chk_132 (ball_cons sub_85 (ball_nil)) ok_132
def inpw_133 : List W := [⟨30,0x1ffff,0x1c000e000700038001c000e0007,0x1fff8,0x1c000e000700038001c000ffff8,0,0,0⟩,⟨1920,0xffffffffffffe0000,0x200010000800040002000100008,0xfffbfffdfffee0000,0x2000100008fffbfffdfffee0008,0,0,0⟩,⟨122880,0x0,0x3c001e000f00078003c001e000f0,0x0,0x3c001e000f00078003c001e000f0,1,0,1⟩,⟨7864320,0x1ffff00000000000000000,0x1c000e000700038001c000e000700,0x1f8ff00000000000000000,0x1c000e01f8ff038001c000e000700,0,0,0⟩,⟨503316480,0x3fffe000000000000000000000,0xe000700038001c000e00070003800,0x38ffe000000000000000000000,0xe0038ffe38001c000e00070003800,0,0,0⟩,⟨32212254720,0x7fffc0000000000000000000000000,0x700038001c000e000700038001c000,0xfffc0000000000000000000000000,0xffff8001c000e000700038001c000,1,0,1⟩,⟨2181570690,0x7fffffffe0000000000003fffe0000,0x4440222011100888044402220111,0x7fbbbfddc0000000000003fddc0000,0x7fbbbfddc0111008880447fddc0111,0,0,0⟩,⟨4363141380,0x7fffc0001ffff,0x1288094404a2025101288094404a20,0x6d77c0001b5df,0x1288094404a2025106d77c9441b5df,0,0,0⟩,⟨8726282760,0x1ffff00000000000000000,0x241292094904a4825241292094904a,0x16fb500000000000000000,0x2412920956fb54825241292094904a,0,0,0⟩,⟨17452565520,0xffff8000000000000,0x492124909248492424921249092484,0x6dbd8000000000000,0x49212490924846dbdc921249092484,0,0,0⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 32723560350 2183136644 30540423706 0x7fffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 32723560350 2183136644 30540423706 0x7fffffffffffffffffffffffffffff 32 32 8 [(511182750,8)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 8) = true := by decide +kernel
lemma sub_133 : SubRefute 32723560350 8 :=
  prove_submat chk_133 (ball_cons sub_86 (ball_nil)) ok_133
def inpw_134 : List W := [⟨43,0x7fff,0x7000e001c0038007000e001c0038007,0x7ff8,0x7000e001c0038007000e001c003fff8,99636529634871814352362126463901713876141604141589856256,0,99636529634871814352362126463901713876141604141589856256⟩,⟨2752,0xfffffffffff8000,0x8001000200040008001000200040008,0xffefffdfffb8000,0x8001000200040008ffefffdfffb8008,1532875531291943342281576213627541223315981780610191360,0,1532875531291943342281576213627541223315981780610191360⟩,⟨176128,0x0,0xf001e003c007800f001e003c007800f0,0x0,0xf001e003c007800f001e003c007800f0,1556446631148370113368875877466520244454604737530040385,0,1556446631148370113368875877466520244454604737530040385⟩,⟨11272192,0x3fffffff000000000000000,0x30006000c00180030006000c001800300,0x3e7ffcff000000000000000,0x30006000c03e7ffcff06000c001800300,5444517870735015415415146640412898230272,0,5444517870735015415415146640412898230272⟩,⟨721420288,0xfffffffc0000000000000000000000,0xc00180030006000c00180030006000c00,0xe7ffcffc0000000000000000000000,0xc00e7ffcffc6000c00180030006000c00,23945335619430369568363795721246031726741224805105728,0,23945335619430369568363795721246031726741224805105728⟩,⟨46170898432,0x7fff000000000000000000000000000000,0x7000e001c0038007000e001c0038007000,0xfff000000000000000000000000000000,0xfffe001c0038007000e001c0038007000,1350326852860559889744165998229192704,0,1350326852860559889744165998229192704⟩,⟨1090785345,0x3fffffff,0x15102a205440a8815102a205440a881510,0x3577eaef,0x15102a205440a8815102a205443577eaef,380083196806060646125226845396479257198064633380864,0,380083196806060646125226845396479257198064633380864⟩,⟨2181570690,0x7fff0001fffc00000000001fffc0000000,0x221044208841108221044208841108221,0x7dde0001f77800000000001f7780000000,0x7dde0443f77811082210443f7781108221,22300745198855141714536958113269983442108416,0,22300745198855141714536958113269983442108416⟩,⟨8726282760,0x7fff000000000000000,0x284a5094a129425284a5094a129425284a,0x57b5000000000000000,0x284a5094a12942557b55094a129425284a,353893661602846604402822509335094472212480,0,353893661602846604402822509335094472212480⟩,⟨34905131040,0xfffe0003fff8000fffe00000000000,0x4084810902120424084810902120424084,0x7ef60001fbd80007ef600000000000,0x40847ef70211fbdc0847ef702120424084,98079714615416887020004801547082570854073776140881756160,0,98079714615416887020004801547082570854073776140881756160⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 46903769835 2728396993 44175372842 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195662256719665248 10)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235115369924139195662256719665248 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 46903769835 2728396993 44175372842 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195662256719665248 10 [(46903593707,10),(46182173419,9),(46903590955,9),(732871403,9),(46903769792,9),(698784361,8),(38177343715,8),(44722031209,8),(732695275,8),(732871360,8),(46892321515,8),(46903593664,8),(11998638795,8),(45812984490,8),(10918505,7),(11274987,7),(187433675,7),(596379875,7),(698616425,7),(732692523,7),(732695232,7),(11814044363,7),(38168168675,7),(38177341475,7),(44034165353,7),(45108169386,7),(45108341376,7),(45812809770,7),(45812981760,7),(46182173376,7),(46903590912,7),(11998638784,7)] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 10) = true := by decide +kernel
lemma sub_134 : SubRefute 46903769835 10 :=
  prove_submat chk_134 (ball_cons sub_120 (ball_cons sub_98 (ball_cons sub_100 (ball_cons sub_113 (ball_cons sub_121 (ball_cons sub_70 (ball_cons sub_78 (ball_cons sub_80 (ball_cons sub_88 (ball_cons sub_89 (ball_cons sub_99 (ball_cons sub_101 (ball_cons sub_110 (ball_cons sub_112 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_31 (ball_cons sub_33 (ball_cons sub_36 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_47 (ball_cons sub_49 (ball_cons sub_50 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_58 (ball_cons sub_59 (ball_cons sub_74 (ball_nil))))))))))))))))))))))))))))))))) ok_134
def inpw_135 : List W := [⟨46,0x7fff,0x7000e001c0038007000e001c0038007,0x7ff8,0x7000e001c0038007000e001c003fff8,99636161246542602324351266628651853297502457254475988992,0,99636161246542602324351266628651853297502457254475988992⟩,⟨2944,0xfffffffffff8000,0x8001000200040008001000200040008,0xffefffdfffb8000,0x8001000200040008ffefffdfffb8008,1532501478216638964315948458040667899630638590374973440,0,1532501478216638964315948458040667899630638590374973440⟩,⟨188416,0x0,0xf001e003c007800f001e003c007800f0,0x0,0xf001e003c007800f001e003c007800f0,1556815019477582141379735712716380823093751624643907649,0,1556815019477582141379735712716380823093751624643907649⟩,⟨12058624,0x3fffffff000000000000000,0x30006000c00180030006000c001800300,0x3e7ffcff000000000000000,0x30006000c03e7ffcff06000c001800300,5444517870735015415415146640412898230272,0,5444517870735015415415146640412898230272⟩,⟨771751936,0xfffffffc0000000000000000000000,0xc00180030006000c00180030006000c00,0xe7ffcffc0000000000000000000000,0xc00e7ffcffc6000c00180030006000c00,24319388694734747533991551308119355412084415040323648,0,24319388694734747533991551308119355412084415040323648⟩,⟨49392123904,0x7fff000000000000000000000000000000,0x7000e001c0038007000e001c0038007000,0xfff000000000000000000000000000000,0xfffe001c0038007000e001c0038007000,1350326852860559889744165998229192704,0,1350326852860559889744165998229192704⟩,⟨2181570690,0x7fff0001fffc000000000000003fff8000,0x111022204440888111022204440888111,0x7eee0001fbb8000000000000003f770000,0x7eee0223fbb8088811102220447f770111,374144419156711147384661890176608293653540667129856,0,374144419156711147384661890176608293653540667129856⟩,⟨4363141380,0x1fffc0007fff,0x16202c405880b1016202c405880b101620,0x1a77c00069df,0x16202c405880b1016202c41a77cb1069df,5938799950094697595706669756829076814507408359424,0,5938799950094697595706669756829076814507408359424⟩,⟨8726282760,0x7fff000000000000000,0x284a5094a129425284a5094a129425284a,0x57b5000000000000000,0x284a5094a12942557b55094a129425284a,353893661602846604402822509335094472212480,0,353893661602846604402822509335094472212480⟩,⟨34905131040,0xfffe0003fff8000fffe00000000000,0x4084810902120424084810902120424084,0x7ef60001fbd80007ef600000000000,0x40847ef70211fbdc0847ef702120424084,98079714615416887020004801547082570854073776140881756160,0,98079714615416887020004801547082570854073776140881756160⟩]
abbrev fn_135 (k : ℕ) (s : St) : Bool := !noptF 50176125870 2728397188 47447728682 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195662256719665248 10)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235115369924139195662256719665248 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_135 : checkNode 50176125870 2728397188 47447728682 0x7fffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195662256719665248 10 [(50175937454,10),(49404185518,9),(50175934510,9),(784001966,9),(50176125824,9),(749914924,8),(41449687462,8),(47994374956,8),(783813550,8),(784001920,8),(50163878830,8),(50175937408,8),(15270994830,8),(45812984490,8),(11717420,7),(12061614,7),(238551950,7),(647498150,7),(749734700,7),(783810606,7),(783813504,7),(15036056462,7),(41439725990,7),(41449685030,7),(45108169386,7),(45108341376,7),(45812809770,7),(45812981760,7),(47256177452,7),(49404185472,7),(50175934464,7),(15270994816,7)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 10) = true := by decide +kernel
lemma sub_135 : SubRefute 50176125870 10 :=
  prove_submat chk_135 (ball_cons sub_123 (ball_cons sub_103 (ball_cons sub_105 (ball_cons sub_115 (ball_cons sub_124 (ball_cons sub_71 (ball_cons sub_79 (ball_cons sub_81 (ball_cons sub_90 (ball_cons sub_91 (ball_cons sub_104 (ball_cons sub_106 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_26 (ball_cons sub_28 (ball_cons sub_32 (ball_cons sub_34 (ball_cons sub_41 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_48 (ball_cons sub_51 (ball_cons sub_52 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_60 (ball_cons sub_61 (ball_cons sub_62 (ball_cons sub_75 (ball_nil))))))))))))))))))))))))))))))))) ok_135
def inpw_136 : List W := [⟨57,0x1ffff,0x1c000e000700038001c000e0007,0x1fff8,0x1c000e000700038001c000ffff8,0,0,0⟩,⟨3648,0xffffffffffffe0000,0x200010000800040002000100008,0xfffbfffdfffee0000,0x2000100008fffbfffdfffee0008,0,0,0⟩,⟨233472,0x0,0x3c001e000f00078003c001e000f0,0x0,0x3c001e000f00078003c001e000f0,0,0,0⟩,⟨14942208,0x3ffffffff00000000000000000,0xc0006000300018000c0006000300,0x3f9fffcff00000000000000000,0xc03f9fffcff018000c0006000300,0,0,0⟩,⟨956301312,0x7fffc0000000000000000000000000,0x700038001c000e000700038001c00,0x78ffc0000000000000000000000000,0x78ffc38001c000e000700038001c00,0,0,0⟩,⟨61203283968,0x0,0x78003c001e000f00078003c001e000,0x0,0x78003c001e000f00078003c001e000,1,0,1⟩,⟨1090785345,0x3ffffffff,0x94404a2025101288094404a202510,0x3b5dfdaef,0x94404a202510128809443b5dfdaef,0,0,0⟩,⟨8726282760,0x1ffff00000000000000000,0x120a4905248292414920a490524829,0x1b7d600000000000000000,0x120a49053b7d62414920a490524829,0,0,0⟩,⟨17452565520,0x7fffc00000000,0x249092484924249212490924849242,0x5b6f400000000,0x249092484924249215b6f524849242,1,0,1⟩,⟨34905131040,0x7fffffffe0000ffff8000000000000,0x402120109008480424021201090084,0x3fdedfef600007fbd8000000000000,0x3fdedfef700847fbdc021201090084,0,0,0⟩]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 62174764665 547359809 61627404856 0x7fffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 62174764665 547359809 61627404856 0x7fffffffffffffffffffffffffffff 32 32 8 [(698784361,8)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 8) = true := by decide +kernel
lemma sub_136 : SubRefute 62174764665 8 :=
  prove_submat chk_136 (ball_cons sub_70 (ball_nil)) ok_136
def inpw_137 : List W := [⟨58,0x0,0xf000f000f000f000f000f000f000f,0x0,0xf000f000f000f000f000f000f000f,1532875622657753502435507716388085393009135040992641088,0,1532875622657753502435507716388085393009135040992641088⟩,⟨3712,0xffffffffffff,0x100010001000100010001000100010,0xffefffefffef,0x100010001000100010ffefffefffef,5444517870735015420137531137681052925952,0,5444517870735015420137531137681052925952⟩,⟨237568,0x0,0x1e001e001e001e001e001e001e001e0,0x0,0x1e001e001e001e001e001e001e001e0,98104039850096224155892938517736986618030911929972690945,0,98104039850096224155892938517736986618030911929972690945⟩,⟨15204352,0xffffffff000000000000,0x6000600060006000600060006000600,0xf9fff9ff000000000000,0x60006000600f9fff9ff060006000600,1556440783691918371770520718003191191339565076988297216,0,1556440783691918371770520718003191191339565076988297216⟩,⟨973078528,0xffffffff00000000000000000000,0x18001800180018001800180018001800,0xe7ffe7ff00000000000000000000,0x1800e7ffe7ff18001800180018001800,98079714615416887021334029463639319564134024905834364928,0,98079714615416887021334029463639319564134024905834364928⟩,⟨62277025792,0xffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000,0x1fff0000000000000000000000000000,0x1fffe000e000e000e000e000e000e000,98079714708210636155184628857970939521656171888113881088,0,98079714708210636155184628857970939521656171888113881088⟩,⟨2181570690,0xffff0000ffff0000000000000000ffff,0x2210221022102210221022102210221,0xfdde0000fdde0000000000000000fdde,0xfdde0221fdde0221022102210221fdde,374237190256737034457561936629041307063021259980800,0,374237190256737034457561936629041307063021259980800⟩,⟨8726282760,0xffff000000000000,0x28522852285228522852285228522852,0xd7ad000000000000,0x2852285228522852d7ad285228522852,5846006549323611672814739330865132078623730171904,0,5846006549323611672814739330865132078623730171904⟩,⟨17452565520,0xffff0000,0x54845484548454845484548454845484,0xab7b0000,0x548454845484548454845484ab7b5484,98079714615439541658864929866997941246478554855351779328,0,98079714615439541658864929866997941246478554855351779328⟩,⟨34905131040,0xffff0000ffff0000ffff00000000,0x81088108810881088108810881088108,0x7ef700007ef700007ef700000000,0x81087ef781087ef781087ef781088108,1349997184476338035817143387291648000,0,1349997184476338035817143387291648000⟩]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 63265550010 2728397952 60537152058 0xffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3585358456496906200177039115183348207184487024997324691488 9)).map (fun l => ⟨0, Nat.sub 3585358456496906200177039115183348207184487024997324691488 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 63265550010 2728397952 60537152058 0xffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3585358456496906200177039115183348207184487024997324691488 9 [(63265312442,9),(63265549952,9),(988286650,8),(988524160,8),(63265312384,8),(45812984490,8),(988286592,7),(45108169386,7),(45108341376,7),(45812809770,7),(45812981760,7),(62292233856,7),(63265308672,7),(954437176,7),(28360312474,7),(28360418944,7),(61083749944,7),(61083979264,7),(63250345658,7),(443025024,6),(27924104832,6),(45108169344,6),(45812809728,6),(715655850,6),(715827840,6),(954207800,6),(954437120,6),(54539062400,6),(61083749888,6),(63250108090,6),(63250345600,6),(11012778,5)] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 9) = true := by decide +kernel
lemma sub_137 : SubRefute 63265550010 9 :=
  prove_submat chk_137 (ball_cons sub_129 (ball_cons sub_130 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_109 (ball_cons sub_112 (ball_cons sub_46 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_67 (ball_cons sub_68 (ball_cons sub_73 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_82 (ball_cons sub_83 (ball_cons sub_128 (ball_cons sub_12 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_44 (ball_cons sub_45 (ball_cons sub_65 (ball_cons sub_66 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_5 (ball_nil))))))))))))))))))))))))))))))))) ok_137
def inpw_138 : List W := [⟨60,0x1ffff,0x1c000e000700038001c000e0007,0x1fff8,0x1c000e000700038001c000ffff8,0,0,0⟩,⟨3840,0xffffffffffffe0000,0x200010000800040002000100008,0xfffbfffdfffee0000,0x2000100008fffbfffdfffee0008,0,0,0⟩,⟨245760,0x0,0x3c001e000f00078003c001e000f0,0x0,0x3c001e000f00078003c001e000f0,0,0,0⟩,⟨15728640,0x3ffffffff00000000000000000,0xc0006000300018000c0006000300,0x3f9fffcff00000000000000000,0xc03f9fffcff018000c0006000300,0,0,0⟩,⟨1006632960,0x7fffc0000000000000000000000000,0x700038001c000e000700038001c00,0x78ffc0000000000000000000000000,0x78ffc38001c000e000700038001c00,0,0,0⟩,⟨64424509440,0x0,0x78003c001e000f00078003c001e000,0x0,0x78003c001e000f00078003c001e000,1,0,1⟩,⟨4363141380,0x3ffffffff,0x94404a2025101288094404a202510,0x3b5dfdaef,0x94404a202510128809443b5dfdaef,0,0,0⟩,⟨8726282760,0x1ffff00000000000000000,0x120a4905248292414920a490524829,0x1b7d600000000000000000,0x120a49053b7d62414920a490524829,0,0,0⟩,⟨17452565520,0x7fffc00000000,0x249092484924249212490924849242,0x5b6f400000000,0x249092484924249215b6f524849242,1,0,1⟩,⟨34905131040,0x7fffffffe0000ffff8000000000000,0x402120109008480424021201090084,0x3fdedfef600007fbd8000000000000,0x3fdedfef700847fbdc021201090084,0,0,0⟩]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 65447120700 547360004 64899760696 0x7fffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 65447120700 547360004 64899760696 0x7fffffffffffffffffffffffffffff 32 32 8 [(749914924,8)] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 8) = true := by decide +kernel
lemma sub_138 : SubRefute 65447120700 8 :=
  prove_submat chk_138 (ball_cons sub_71 (ball_nil)) ok_138
def inpw_139 : List W := [⟨47,0x3fffffff,0x38007000e001c0038007000e001c0038007,0x3ffc7ff8,0x38007000e001c0038007000e001fffc7ff8,0,0,0⟩,⟨3008,0x3ffffffffffffffc0000000,0x40008001000200040008001000200040008,0x3ffbfff7ffefffdc0000000,0x4000800100023ffbfff7ffefffdc0040008,0,0,0⟩,⟨192512,0x0,0xf801f003e007c00f801f003e007c00f801f0,0x0,0xf801f003e007c00f801f003e007c00f801f0,0,0,0⟩,⟨12320768,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,0,0,0⟩,⟨788529152,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0,0,0⟩,⟨17043521,0x1fffc0007fff,0x9081210242048409081210242048409081210,0x1b7bc0006def,0x90812102420484090812102421b7bc9086def,0,0,0⟩,⟨34087042,0x7fff000000000000000fffe00000000000,0x2108421084210842108421084210842108421,0x7bde000000000000000f7bc00000000000,0x210fbde084210842108421f7bc10842108421,0,0,0⟩,⟨68174084,0x7fff00000003fff8000,0x142028405080a10142028405080a1014202840,0x57bf00000002bdf8000,0x142028405080a10142057bf5080a102bdfa840,1,0,1⟩,⟨136348168,0x1fffc0000000000000000000000,0x2045408a8115022a045408a8115022a045408a,0xfdd40000000000000000000000,0x2045408a8114fdd6045408a8115022a045408a,0,0,0⟩,⟨545392672,0x3fff8000fffe0003fff8000000000000000000,0x820104020804100820104020804100820104,0x3f7d8000fdf60003f7d8000000000000000000,0x3f7d8104fdf60413f7d8104020804100820104,0,0,0⟩]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 801045487 580913605 220131882 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 801045487 580913605 220131882 0x3fffffffffffffffffffffffffffffffffffff 32 32 9 [(732871403,9)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 9) = true := by decide +kernel
lemma sub_139 : SubRefute 801045487 9 :=
  prove_submat chk_139 (ball_cons sub_113 (ball_nil)) ok_139
def inpw_140 : List W := [⟨59,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,0,0,0⟩,⟨3776,0xffffffffffffffff0000,0x1000100010001000100010001000100010,0xffefffefffefffef0000,0x10001000100010ffefffefffefffef0010,0,0,0⟩,⟨241664,0x0,0x3e003e003e003e003e003e003e003e003e0,0x0,0x3e003e003e003e003e003e003e003e003e0,0,0,0⟩,⟨15466496,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,0,0,0⟩,⟨989855744,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,0,0,0⟩,⟨17043521,0xffffffff,0x242024202420242024202420242024202420,0xdbdfdbdf,0x2420242024202420242024202420dbdfdbdf,0,0,0⟩,⟨34087042,0xffff0000000000000000ffff00000000,0x84108410841084108410841084108410841,0xf7be0000000000000000f7be00000000,0x841f7be0841084108410841f7be08410841,0,0,0⟩,⟨136348168,0xffff00000000000000000000,0x409240924092409240924092409240924092,0xbf6d00000000000000000000,0x409240924092bf6d40924092409240924092,0,0,0⟩,⟨272696336,0xffff000000000000,0x910491049104910491049104910491049104,0x6efb000000000000,0x910491049104910491046efb910491049104,1,0,1⟩,⟨545392672,0xffff0000ffff0000ffff0000000000000000,0x20802080208020802080208020802080208,0xfdf70000fdf70000fdf70000000000000000,0xfdf70208fdf70208fdf70208020802080208,0,0,0⟩]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 1005567739 580914369 424653370 0xffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 1005567739 580914369 424653370 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(732871403,9)] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : (rs_140).all (fn_140 9) = true := by decide +kernel
lemma sub_140 : SubRefute 1005567739 9 :=
  prove_submat chk_140 (ball_cons sub_113 (ball_nil)) ok_140
def inpw_141 : List W := [⟨62,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,0,0,0⟩,⟨3968,0xffffffffffffffff0000,0x1000100010001000100010001000100010,0xffefffefffefffef0000,0x10001000100010ffefffefffefffef0010,0,0,0⟩,⟨253952,0x0,0x3e003e003e003e003e003e003e003e003e0,0x0,0x3e003e003e003e003e003e003e003e003e0,0,0,0⟩,⟨16252928,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,0,0,0⟩,⟨1040187392,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,0,0,0⟩,⟨34087042,0xffff00000000000000000000ffff0000,0x42104210421042104210421042104210421,0xfbde00000000000000000000fbde0000,0x421fbde04210421042104210421fbde0421,0,0,0⟩,⟨68174084,0xffff0000ffff,0x284028402840284028402840284028402840,0xd7bf0000d7bf,0x284028402840284028402840d7bf2840d7bf,0,0,0⟩,⟨136348168,0xffff00000000000000000000,0x409240924092409240924092409240924092,0xbf6d00000000000000000000,0x409240924092bf6d40924092409240924092,0,0,0⟩,⟨272696336,0xffff000000000000,0x910491049104910491049104910491049104,0x6efb000000000000,0x910491049104910491046efb910491049104,1,0,1⟩,⟨545392672,0xffff0000ffff0000ffff0000000000000000,0x20802080208020802080208020802080208,0xfdf70000fdf70000fdf70000000000000000,0xfdf70208fdf70208fdf70208020802080208,0,0,0⟩]
abbrev fn_141 (k : ℕ) (s : St) : Bool := !noptF 1056698302 580914564 475783738 0xffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_141 : List St := (inpw_141.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_141 : checkNode 1056698302 580914564 475783738 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(784001966,9)] inpw_141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_141 : (rs_141).all (fn_141 9) = true := by decide +kernel
lemma sub_141 : SubRefute 1056698302 9 :=
  prove_submat chk_141 (ball_cons sub_115 (ball_nil)) ok_141
def inpw_142 : List W := [⟨47,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0,0,0⟩,⟨3008,0xffffffffffffff0000000,0x800200080020008002000800200080020008,0xffdfff7ffdfff70000000,0x800200080020008ffdfff7ffdfff70020008,262144,0,262144⟩,⟨12320768,0xfffffff000000000000000000000,0x7001c007001c007001c007001c007001c0070,0xfe3ff8f000000000000000000000,0x7001c0070fe3ff8f01c007001c007001c0070,0,0,0⟩,⟨788529152,0xfffffff0000000000000000000000000000,0x3800e003800e003800e003800e003800e00380,0xf1ffc7f0000000000000000000000000000,0x380f1ffc7f0e003800e003800e003800e00380,4096,0,4096⟩,⟨50465865728,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0,0,0⟩,⟨1090781249,0x3fff0003fff,0x49012404901240490124049012404901240490,0x3b6f0003b6f,0x4901240490124049012404901243b6f1243b6f,64,0,64⟩,⟨2181562498,0x3fff0003fff00000000000000fffc0000000000,0x2100840210084021008402100840210084021,0x3fde0003fde00000000000000ff780000000000,0x3fde0087fde00840210084021ff780210084021,0,0,0⟩,⟨4363124996,0x3fff0000000fffc000,0x94025009402500940250094025009402500940,0x36bf0000000dafc000,0x9402500940250094025036bf2500940dafc940,1,0,1⟩,⟨8726249992,0x3fff000000000000000000000,0x120a482920a482920a482920a482920a482920a,0x2df5000000000000000000000,0x120a482920a482adf5482920a482920a482920a,0,0,0⟩,⟨34904999968,0xfffc000fffc000fffc00000000000000000,0x200480120048012004801200480120048012004,0x7fec0007fec0007fec00000000000000000,0x20047fee0047fee0047fee00480120048012004,0,0,0⟩]
abbrev fn_142 (k : ℕ) (s : St) : Bool := !noptF 51266718703 2728397253 48538321450 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_142 : List St := (inpw_142.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_142 : checkNode 51266718703 2728397253 48538321450 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(46903593707,10),(50175937454,10),(50478189551,10),(51266715695,10)] inpw_142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_142 : (rs_142).all (fn_142 10) = true := by decide +kernel
lemma sub_142 : SubRefute 51266718703 10 :=
  prove_submat chk_142 (ball_cons sub_120 (ball_cons sub_123 (ball_cons sub_125 (ball_cons sub_127 (ball_nil))))) ok_142
def inpw_143 : List W := [⟨59,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨3776,0x1ffffffffffffffffe0000,0x8000400020001000080004000200010,0x1ffeffff7fffbfffde0000,0x8000400021ffeffff7fffbfffde0010,0,0,0⟩,⟨241664,0x0,0x1f000f8007c003e001f000f8007c003e0,0x0,0x1f000f8007c003e001f000f8007c003e0,1,0,1⟩,⟨989855744,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨63350767616,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0,0,0⟩,⟨1090523201,0x3ffffffff,0x1210090804840242012100908048402420,0x3b7bfdbdf,0x12100908048402420121009083b7bfdbdf,0,0,0⟩,⟨2181046402,0xffff80003fffe000000007fffc00000000,0x20801040082004100208010400820041,0xffdf00003ff7c000000007fef800000000,0xffdf00107ff7c00410020ffef800820041,0,0,0⟩,⟨8724185608,0x0,0x2449122489124489224491224891244892,0x0,0x2449122489124489224491224891244892,0,0,0⟩,⟨17448371216,0xffff8000000000000,0x4882244112208910448822441122089104,0xb77d8000000000000,0x48822441122089104b77da441122089104,1,0,1⟩,⟨34896742432,0x7fffc0001ffff00000000000000000,0x8104408220411020881044082204110208,0x3f7dc0000fdf700000000000000000,0x81043f7de0410fdf781044082204110208,0,0,0⟩]
abbrev fn_143 (k : ℕ) (s : St) : Bool := !noptF 64340868859 2717912257 61622956602 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_143 : List St := (inpw_143.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_143 : checkNode 64340868859 2717912257 61622956602 0xffffffffffffffffffffffffffffffffff 32 32 8 [(46892321515,8)] inpw_143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_143 : (rs_143).all (fn_143 8) = true := by decide +kernel
lemma sub_143 : SubRefute 64340868859 8 :=
  prove_submat chk_143 (ball_cons sub_99 (ball_nil)) ok_143
def inpw_144 : List W := [⟨59,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,0,0,0⟩,⟨3776,0x7ffffffffffffff8000,0x80010002000400080010002000400080010,0x7fefffdfffbfff78000,0x80010002000400087fefffdfffbfff78010,0,0,0⟩,⟨15466496,0x1fffffff8000000000000000000,0x7000e001c0038007000e001c0038007000e0,0x1fc7ff8f8000000000000000000,0x7000e001c1fc7ff8f80e001c0038007000e0,0,0,0⟩,⟨989855744,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,0,0,0⟩,⟨63350767616,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0,0,0⟩,⟨1090781249,0x3fffffff,0x4900920124024804900920124024804900920,0x3b6ff6df,0x490092012402480490092012402483b6ff6df,0,0,0⟩,⟨2181562498,0x3fff8000fffe000000000000001fffc0000000,0x208041008201040208041008201040208041,0x3fdf0000ff7c000000000000001fef80000000,0x3fdf0041ff7c010402080410083fef80208041,0,0,0⟩,⟨8726249992,0x3fff8000000000000000000,0x9091212242448489091212242448489091212,0x36f68000000000000000000,0x90912122424484b6f69212242448489091212,0,0,0⟩,⟨17452499984,0xfffe00000000000,0x12422484490892112422484490892112422484,0xb6f600000000000,0x12422484490892112422484b6f692112422484,1,0,1⟩,⟨34904999968,0x7fff0001fffc0007fff000000000000000,0x20044008801100220044008801100220044008,0x3ff70000ffdc0003ff7000000000000000,0x20043ff78010ffde0043ff7801100220044008,0,0,0⟩]
abbrev fn_144 (k : ℕ) (s : St) : Bool := !noptF 64356093691 2728398017 61627695674 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_144 : List St := (inpw_144.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_144 : checkNode 64356093691 2728398017 61627695674 0x3fffffffffffffffffffffffffffffffffffff 32 32 10 [(46903593707,10)] inpw_144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_144 : (rs_144).all (fn_144 10) = true := by decide +kernel
lemma sub_144 : SubRefute 64356093691 10 :=
  prove_submat chk_144 (ball_cons sub_120 (ball_nil)) ok_144
def inpw_145 : List W := [⟨62,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨3968,0x1ffffffffffffffffe0000,0x8000400020001000080004000200010,0x1ffeffff7fffbfffde0000,0x8000400021ffeffff7fffbfffde0010,0,0,0⟩,⟨253952,0x0,0x1f000f8007c003e001f000f8007c003e0,0x0,0x1f000f8007c003e001f000f8007c003e0,1,0,1⟩,⟨1040187392,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨66571993088,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0,0,0⟩,⟨2181046402,0xffff80003fffe0000000000003fffe0000,0x10800840042002100108008400420021,0xffef00003ffbc0000000000003ffbc0000,0xffef00087ffbc0021001080087ffbc0021,0,0,0⟩,⟨4362092804,0x7fffc0001ffff,0x1220091004880244012200910048802440,0x76efc0001dbbf,0x12200910048802440122076efc4881dbbf,0,0,0⟩,⟨8724185608,0x0,0x2449122489124489224491224891244892,0x0,0x2449122489124489224491224891244892,0,0,0⟩,⟨17448371216,0xffff8000000000000,0x4882244112208910448822441122089104,0xb77d8000000000000,0x48822441122089104b77da441122089104,1,0,1⟩,⟨34896742432,0x7fffc0001ffff00000000000000000,0x8104408220411020881044082204110208,0x3f7dc0000fdf700000000000000000,0x81043f7de0410fdf781044082204110208,0,0,0⟩]
abbrev fn_145 (k : ℕ) (s : St) : Bool := !noptF 67612438462 2717912452 64894526010 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_145 : checkNode 67612438462 2717912452 64894526010 0xffffffffffffffffffffffffffffffffff 32 32 8 [(50163878830,8)] inpw_145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : (rs_145).all (fn_145 8) = true := by decide +kernel
lemma sub_145 : SubRefute 67612438462 8 :=
  prove_submat chk_145 (ball_cons sub_104 (ball_nil)) ok_145
def inpw_146 : List W := [⟨62,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,0,0,0⟩,⟨3968,0x7ffffffffffffff8000,0x80010002000400080010002000400080010,0x7fefffdfffbfff78000,0x80010002000400087fefffdfffbfff78010,0,0,0⟩,⟨16252928,0x1fffffff8000000000000000000,0x7000e001c0038007000e001c0038007000e0,0x1fc7ff8f8000000000000000000,0x7000e001c1fc7ff8f80e001c0038007000e0,0,0,0⟩,⟨1040187392,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,0,0,0⟩,⟨66571993088,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0,0,0⟩,⟨2181562498,0x3fff8000fffe0000000000000000003fff8000,0x108021004200840108021004200840108021,0x3fef0000ffbc0000000000000000003fef0000,0x3fef0021ffbc0084010802100420087fef0021,0,0,0⟩,⟨4363124996,0x1fffc0007fff,0x4a00940128025004a00940128025004a00940,0x1dafc00076bf,0x4a00940128025004a009401281dafc4a076bf,0,0,0⟩,⟨8726249992,0x3fff8000000000000000000,0x9091212242448489091212242448489091212,0x36f68000000000000000000,0x90912122424484b6f69212242448489091212,0,0,0⟩,⟨17452499984,0xfffe00000000000,0x12422484490892112422484490892112422484,0xb6f600000000000,0x12422484490892112422484b6f692112422484,1,0,1⟩,⟨34904999968,0x7fff0001fffc0007fff000000000000000,0x20044008801100220044008801100220044008,0x3ff70000ffdc0003ff7000000000000000,0x20043ff78010ffde0043ff7801100220044008,0,0,0⟩]
abbrev fn_146 (k : ℕ) (s : St) : Bool := !noptF 67628437438 2728398212 64900039226 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_146 : checkNode 67628437438 2728398212 64900039226 0x3fffffffffffffffffffffffffffffffffffff 32 32 10 [(50175937454,10)] inpw_146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : (rs_146).all (fn_146 10) = true := by decide +kernel
lemma sub_146 : SubRefute 67628437438 10 :=
  prove_submat chk_146 (ball_cons sub_123 (ball_nil)) ok_146
def inpw_147 : List W := [⟨47,0x3fffffffff,0x1c0003800070000e0001c0003800070000e0001c000380007,0x3fffc7fff8,0x1c0003800070000e0001c0003800070000e0001ffffc7fff8,20774258036540223431727972129701888,0,20774258036540223431727972129701888⟩,⟨3008,0x3ffffffffffffffffffc000000000,0x2000040000800010000200004000080001000020000400008,0x3fffbffff7fffeffffdc000000000,0x200004000080001000023fffbffff7fffeffffdc000400008,1427247692705959881058286043254485898449911808,0,1427247692705959881058286043254485898449911808⟩,⟨192512,0x0,0x7c000f8001f0003e0007c000f8001f0003e0007c000f8001f0,0x0,0x7c000f8001f0003e0007c000f8001f0003e0007c000f8001f0,98104039941439727954839607466584197922527861761651249152,0,98104039941439727954839607466584197922527861761651249152⟩,⟨12320768,0xfffffffffc0000000000000000000000000000,0x3800070000e0001c0003800070000e0001c0003800070000e00,0xfe3fffc7fc0000000000000000000000000000,0x3800070000e00fe3fffc7fc070000e0001c0003800070000e00,1329227995784915872903807060280344576,0,1329227995784915872903807060280344576⟩,⟨788529152,0x3fffffffff00000000000000000000000000000000000000,0x1c0003800070000e0001c0003800070000e0001c000380007000,0x3c7fff8fff00000000000000000000000000000000000000,0x1c003c7fff8fff0e0001c0003800070000e0001c000380007000,1532495540865894302876217762165724598765661011132284928,0,1532495540865894302876217762165724598765661011132284928⟩,⟨50465865728,0x1ffffc00000000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1fffc00000000000000000000000000000000000000000000000,0x1ffffc00078000f0001e0003c00078000f0001e0003c00078000,99612210157732678124858645046229510338752520745442607104,0,99612210157732678124858645046229510338752520745442607104⟩,⟨1090785345,0x1ffffc00007ffff,0x2484049080921012420248404908092101242024840490809210,0x1db7bc000076def,0x24840490809210124202484049080921012421db7bc490876def,23951088854879582242821797633572362966623635594281024,0,23951088854879582242821797633572362966623635594281024⟩,⟨2181570690,0x1ffffc00007ffff0000000000000000000ffffe00000000000000,0x108402108042100842010840210804210084201084021080421,0x1fef7800007fbde0000000000000000000ff7bc00000000000000,0x1fef780210ffbde0084201084021080421ff7bc01084021080421,1556814928133724277259838525448791005118159145167486976,0,1556814928133724277259838525448791005118159145167486976⟩,⟨4363141380,0x7ffff0000000003ffff80000,0x4a100942012840250804a100942012840250804a100942012840,0x6d7bf00000000036bdf80000,0x4a100942012840250804a10094206d7bf250804a1036bdf92840,374235763357493472224642636469544121115507819806721,0,374235763357493472224642636469544121115507819806721⟩,⟨8726282760,0x1ffffc0000000000000000000000000000,0x9022920452408a481149022920452408a481149022920452408a,0x16fdd40000000000000000000000000000,0x9022920452408a481156fdd520452408a481149022920452408a,98079720552767288591727315019317583175763408765520445440,0,98079720552767288591727315019317583175763408765520445440⟩,⟨34905131040,0x3ffff80000ffffe00003ffff800000000000000000000000,0x10041200824010480209004120082401048020900412008240104,0x1ff7d800007fdf600001ff7d800000000000000000000000,0x100411ff7dc01047fdf700411ff7dc01048020900412008240104,85070591730234615865843651857942052864,0,85070591730234615865843651857942052864⟩]
abbrev fn_147 (k : ℕ) (s : St) : Bool := !noptF 51266911215 2728397253 48538513962 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_147 : List St := (inpw_147.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313155684316532274748383626135807268882464 11)).map (fun l => ⟨0, Nat.sub 3487278741881489313155684316532274748383626135807268882464 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_147 : checkNode 51266911215 2728397253 48538513962 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313155684316532274748383626135807268882464 11 [(46903769835,11),(50176125870,11),(51266718703,11),(46903593707,10),(50175937454,10),(50478189551,10),(51266715695,10),(801045487,10),(46182173419,9),(46903590955,9),(49404185518,9),(50175934510,9),(732871403,9),(766958445,9),(784001966,9),(800852975,9),(42540468711,9),(46903769792,9),(49085156205,9),(50176125824,9),(51254397935,9),(16361780175,9),(12323823,8),(698784361,8),(749914924,8),(800849967,8),(38177343715,8),(41449687462,8),(44722031209,8),(47994374956,8),(11983725,8),(664537575,8)] inpw_147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_147 : (rs_147).all (fn_147 11) = true := by decide +kernel
lemma sub_147 : SubRefute 51266911215 11 :=
  prove_submat chk_147 (ball_cons sub_134 (ball_cons sub_135 (ball_cons sub_142 (ball_cons sub_120 (ball_cons sub_123 (ball_cons sub_125 (ball_cons sub_127 (ball_cons sub_139 (ball_cons sub_98 (ball_cons sub_100 (ball_cons sub_103 (ball_cons sub_105 (ball_cons sub_113 (ball_cons sub_114 (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_119 (ball_cons sub_121 (ball_cons sub_122 (ball_cons sub_124 (ball_cons sub_126 (ball_cons sub_131 (ball_cons sub_69 (ball_cons sub_70 (ball_cons sub_71 (ball_cons sub_72 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_80 (ball_cons sub_81 (ball_cons sub_84 (ball_cons sub_87 (ball_nil))))))))))))))))))))))))))))))))) ok_147
def inpw_148 : List W := [⟨59,0xfffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f,0xffff0,0xf0000f0000f0000f0000f0000f0000f0000f0000fffff0,92771105471734490999588919374919700526797946880,0,92771105471734490999588919374919700526797946880⟩,⟨3776,0xffffffffffffffffffff00000,0x10000100001000010000100001000010000100001000010,0xfffeffffeffffeffffef00000,0x1000010000100001000010fffeffffeffffeffffef00010,68719476736,0,68719476736⟩,⟨241664,0x0,0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0,0x0,0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0,99612210249076525098613897283739784194725588927980245056,0,99612210249076525098613897283739784194725588927980245056⟩,⟨15466496,0xffffffffff0000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c00,0xfe3fffe3ff0000000000000000000000000,0x1c0001c0001c00fe3fffe3ff01c0001c0001c0001c0001c00,22300745198530623160878531386482428301279232,0,22300745198530623160878531386482428301279232⟩,⟨989855744,0xffffffffff00000000000000000000000000000000000,0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e000,0xf1ffff1fff00000000000000000000000000000000000,0xe000f1ffff1fff0e0000e0000e0000e0000e0000e0000e000,99636155399109153755848132978055907011810095872440532992,0,99636155399109153755848132978055907011810095872440532992⟩,⟨63350767616,0xfffff000000000000000000000000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000,0xffff000000000000000000000000000000000000000000000,0xfffff0000f0000f0000f0000f0000f0000f0000f0000f0000,99636155399108810837643190105330005445479834856508620800,0,99636155399108810837643190105330005445479834856508620800⟩,⟨1090785345,0xffffffffff,0x12420124201242012420124201242012420124201242012420,0xedbdfedbdf,0x1242012420124201242012420124201242012420edbdfedbdf,374235763014573916954996297508767997989212905537536,0,374235763014573916954996297508767997989212905537536⟩,⟨2181570690,0xfffff00000fffff00000000000000000000fffff0000000000,0x841008410084100841008410084100841008410084100841,0xff7be00000ff7be00000000000000000000ff7be0000000000,0xff7be00841ff7be00841008410084100841ff7be0084100841,98103659858242916448346063981759654516251236537540280320,0,98103659858242916448346063981759654516251236537540280320⟩,⟨8726282760,0xfffff0000000000000000000000000,0x24092240922409224092240922409224092240922409224092,0xdbf6d0000000000000000000000000,0x24092240922409224092dbf6d2409224092240922409224092,79228162514264337593543950336,0,79228162514264337593543950336⟩,⟨17452565520,0xfffff000000000000000,0x49104491044910449104491044910449104491044910449104,0xb6efb000000000000000,0x491044910449104491044910449104b6efb491044910449104,1556820775567172845783421995993419335823307728519958529,0,1556820775567172845783421995993419335823307728519958529⟩,⟨34905131040,0xfffff00000fffff00000fffff00000000000000000000,0x80208802088020880208802088020880208802088020880208,0x7fdf7000007fdf7000007fdf700000000000000000000,0x802087fdf7802087fdf7802087fdf780208802088020880208,5846006897772755724374279580509823354780044492800,0,5846006897772755724374279580509823354780044492800⟩]
abbrev fn_148 (k : ℕ) (s : St) : Bool := !noptF 64356335355 2728398017 61627937338 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_148 : List St := (inpw_148.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586914897280598118548809641052419901842293913930642626592 11)).map (fun l => ⟨0, Nat.sub 3586914897280598118548809641052419901842293913930642626592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_148 : checkNode 64356335355 2728398017 61627937338 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586914897280598118548809641052419901842293913930642626592 11 [(46903769835,11),(64356093691,11),(46903593707,10),(63265550010,10),(1005567739,10),(46182173419,9),(46903590955,9),(732871403,9),(1005326075,9),(46903769792,9),(63265312442,9),(63265549952,9),(29451204315,9),(62174764665,9),(64340868859,9),(698784361,8),(38177343715,8),(44722031209,8),(460064475,8),(732695275,8),(732871360,8),(988286650,8),(988524160,8),(28998108891,8),(46892321515,8),(46903593664,8),(63265312384,8),(11998638795,8),(45812984490,8),(10918505,7),(11274987,7),(14945913,7)] inpw_148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_148 : (rs_148).all (fn_148 11) = true := by decide +kernel
lemma sub_148 : SubRefute 64356335355 11 :=
  prove_submat chk_148 (ball_cons sub_134 (ball_cons sub_144 (ball_cons sub_120 (ball_cons sub_137 (ball_cons sub_140 (ball_cons sub_98 (ball_cons sub_100 (ball_cons sub_113 (ball_cons sub_117 (ball_cons sub_121 (ball_cons sub_129 (ball_cons sub_130 (ball_cons sub_132 (ball_cons sub_136 (ball_cons sub_143 (ball_cons sub_70 (ball_cons sub_78 (ball_cons sub_80 (ball_cons sub_85 (ball_cons sub_88 (ball_cons sub_89 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_94 (ball_cons sub_99 (ball_cons sub_101 (ball_cons sub_109 (ball_cons sub_110 (ball_cons sub_112 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_29 (ball_nil))))))))))))))))))))))))))))))))) ok_148
def inpw_149 : List W := [⟨62,0xfffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f,0xffff0,0xf0000f0000f0000f0000f0000f0000f0000f0000fffff0,92771105471734490999588919374919700526797946880,0,92771105471734490999588919374919700526797946880⟩,⟨3968,0xffffffffffffffffffff00000,0x10000100001000010000100001000010000100001000010,0xfffeffffeffffeffffef00000,0x1000010000100001000010fffeffffeffffeffffef00010,68719476736,0,68719476736⟩,⟨253952,0x0,0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0,0x0,0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0,99612210249076525098613897283739784194725588927980245056,0,99612210249076525098613897283739784194725588927980245056⟩,⟨16252928,0xffffffffff0000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c00,0xfe3fffe3ff0000000000000000000000000,0x1c0001c0001c00fe3fffe3ff01c0001c0001c0001c0001c00,22300745198530623160878531386482428301279232,0,22300745198530623160878531386482428301279232⟩,⟨1040187392,0xffffffffff00000000000000000000000000000000000,0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e000,0xf1ffff1fff00000000000000000000000000000000000,0xe000f1ffff1fff0e0000e0000e0000e0000e0000e0000e000,99636155399109153755848132978055907011810095872440532992,0,99636155399109153755848132978055907011810095872440532992⟩,⟨66571993088,0xfffff000000000000000000000000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000,0xffff000000000000000000000000000000000000000000000,0xfffff0000f0000f0000f0000f0000f0000f0000f0000f0000,99636155399108810837643190105330005445479834856508620800,0,99636155399108810837643190105330005445479834856508620800⟩,⟨2181570690,0xfffff00000fffff0000000000000000000000000fffff00000,0x421004210042100421004210042100421004210042100421,0xffbde00000ffbde0000000000000000000000000ffbde00000,0xffbde00421ffbde0042100421004210042100421ffbde00421,98103659858242916448346063981759654516251236537540280320,0,98103659858242916448346063981759654516251236537540280320⟩,⟨4363141380,0xfffff00000fffff,0x12840128401284012840128401284012840128401284012840,0xed7bf00000ed7bf,0x12840128401284012840128401284012840ed7bf12840ed7bf,374235763014573916954996297508767997989212905537536,0,374235763014573916954996297508767997989212905537536⟩,⟨8726282760,0xfffff0000000000000000000000000,0x24092240922409224092240922409224092240922409224092,0xdbf6d0000000000000000000000000,0x24092240922409224092dbf6d2409224092240922409224092,79228162514264337593543950336,0,79228162514264337593543950336⟩,⟨17452565520,0xfffff000000000000000,0x49104491044910449104491044910449104491044910449104,0xb6efb000000000000000,0x491044910449104491044910449104b6efb491044910449104,1556820775567172845783421995993419335823307728519958529,0,1556820775567172845783421995993419335823307728519958529⟩,⟨34905131040,0xfffff00000fffff00000fffff00000000000000000000,0x80208802088020880208802088020880208802088020880208,0x7fdf7000007fdf7000007fdf700000000000000000000,0x802087fdf7802087fdf7802087fdf780208802088020880208,5846006897772755724374279580509823354780044492800,0,5846006897772755724374279580509823354780044492800⟩]
abbrev fn_149 (k : ℕ) (s : St) : Bool := !noptF 67628691390 2728398212 64900293178 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586914897280598118548809641052419901842293913930642626592 11)).map (fun l => ⟨0, Nat.sub 3586914897280598118548809641052419901842293913930642626592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_149 : checkNode 67628691390 2728398212 64900293178 0xffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586914897280598118548809641052419901842293913930642626592 11 [(50176125870,11),(67628437438,11),(50175937454,10),(63265550010,10),(1056698302,10),(49404185518,9),(50175934510,9),(784001966,9),(1056444350,9),(50176125824,9),(63265312442,9),(63265549952,9),(32723560350,9),(65447120700,9),(67612438462,9),(749914924,8),(41449687462,8),(47994374956,8),(511182750,8),(783813550,8),(784001920,8),(988286650,8),(988524160,8),(32220120990,8),(50163878830,8),(50175937408,8),(63265312384,8),(15270994830,8),(45812984490,8),(11717420,7),(12061614,7),(15732540,7)] inpw_149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : (rs_149).all (fn_149 11) = true := by decide +kernel
lemma sub_149 : SubRefute 67628691390 11 :=
  prove_submat chk_149 (ball_cons sub_135 (ball_cons sub_146 (ball_cons sub_123 (ball_cons sub_137 (ball_cons sub_141 (ball_cons sub_103 (ball_cons sub_105 (ball_cons sub_115 (ball_cons sub_118 (ball_cons sub_124 (ball_cons sub_129 (ball_cons sub_130 (ball_cons sub_133 (ball_cons sub_138 (ball_cons sub_145 (ball_cons sub_71 (ball_cons sub_79 (ball_cons sub_81 (ball_cons sub_86 (ball_cons sub_90 (ball_cons sub_91 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_95 (ball_cons sub_104 (ball_cons sub_106 (ball_cons sub_109 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_26 (ball_cons sub_28 (ball_cons sub_30 (ball_nil))))))))))))))))))))))))))))))))) ok_149
def inpw_150 : List W := [⟨63,0xfffffffff,0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f,0xfffc3fff0,0x3c000f0003c000f0003c000f0003c000f0003c000ffffc3fff0,0,0,0⟩,⟨4032,0x3ffffffffffffffffffffff000000000,0x400010000400010000400010000400010000400010000400010,0x3ffeffffbfffeffffbfffef000000000,0x40001000040001000043ffeffffbfffeffffbfffef000400010,0,0,0⟩,⟨16515072,0x3ffffffffc0000000000000000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e0,0x3fe1fff87c0000000000000000000000000000000,0x78001e000783fe1fff87c01e00078001e00078001e00078001e0,0,0,0⟩,⟨1056964608,0x3ffffffffc0000000000000000000000000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e00,0x3e1fff87fc0000000000000000000000000000000000000000,0x7803e1fff87fc1e00078001e00078001e00078001e00078001e00,0,0,0⟩,⟨67645734912,0xffffc0000000000000000000000000000000000000000000000000,0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,0x7ffc0000000000000000000000000000000000000000000000000,0x7fffe000f8003e000f8003e000f8003e000f8003e000f8003e000,0,0,0⟩,⟨1090781249,0x3ffff00003ffff,0x88802220088802220088802220088802220088802220088802220,0x3dddf00003dddf,0x8880222008880222008880222008880222008883dddf08883dddf,4096,0,4096⟩,⟨2181562498,0xffffc0000ffffc0000000000000000000000ffffc0000000000000,0x1040041001040041001040041001040041001040041001040041,0xffef80000ffef80000000000000000000000ffef80000000000000,0xffef80041ffef80041001040041001040041ffef80041001040041,0,0,0⟩,⟨4363124996,0x3ffff000000000ffffc0000,0x112004480112004480112004480112004480112004480112004480,0x3bb7f000000000eedfc0000,0x11200448011200448011200448011203bb7f112004480eedfc4480,262208,0,262208⟩,⟨8726249992,0xffffc0000000000000000000000000000000,0x220488812220488812220488812220488812220488812220488812,0xddfb40000000000000000000000000000000,0x220488812220488812ddfb48812220488812220488812220488812,0,0,0⟩,⟨17452499984,0xffffc0000000000000000000000,0x444111104444111104444111104444111104444111104444111104,0xbbbec0000000000000000000000,0x444111104444111104444111104bbbed1104444111104444111104,262145,0,262145⟩,⟨34904999968,0x3ffff00003ffff00003ffff000000000000000000000000000,0x800220008800220008800220008800220008800220008800220008,0x1fff700001fff700001fff7000000000000000000000000000,0x80021fff780021fff780021fff7800220008800220008800220008,0,0,0⟩]
abbrev fn_150 (k : ℕ) (s : St) : Bool := !noptF 68719218687 2728398277 65990820410 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_150 : List St := (inpw_150.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_150 : checkNode 68719218687 2728398277 65990820410 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11 [(51266718703,11),(64356093691,11),(67628437438,11),(46903593707,10)] inpw_150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_150 : (rs_150).all (fn_150 11) = true := by decide +kernel
lemma sub_150 : SubRefute 68719218687 11 :=
  prove_submat chk_150 (ball_cons sub_142 (ball_cons sub_144 (ball_cons sub_146 (ball_cons sub_120 (ball_nil))))) ok_150
def inpw_151 : List W := [⟨63,0xffffffffffff,0xf00000f00000f00000f00000f00000f00000f00000f00000f00000f00000f00000f,0xfffff0fffff0,0xf00000f00000f00000f00000f00000f00000f00000f00000f00000ffffff0fffff0,0,0,0⟩,⟨4032,0xffffffffffffffffffffffffffffff000000000000,0x10000010000010000010000010000010000010000010000010000010000010000010,0xffffefffffefffffefffffefffffef000000000000,0x10000010000010000010000010ffffefffffefffffefffffefffffef000010000010,0,0,0⟩,⟨258048,0x0,0x7e00007e00007e00007e00007e00007e00007e00007e00007e00007e00007e00007e0,0x0,0x7e00007e00007e00007e00007e00007e00007e00007e00007e00007e00007e00007e0,262144,0,262144⟩,⟨16515072,0xffffffffffff000000000000000000000000000000000000000000,0x7800007800007800007800007800007800007800007800007800007800007800007800,0xff87ffff87ff000000000000000000000000000000000000000000,0x7800007800007800ff87ffff87ff007800007800007800007800007800007800007800,0,0,0⟩,⟨1056964608,0xffffffffffff000000000000000000000000000000000000000000000000000000,0x78000078000078000078000078000078000078000078000078000078000078000078000,0xf87ffff87fff000000000000000000000000000000000000000000000000000000,0x78000f87ffff87fff078000078000078000078000078000078000078000078000078000,0,0,0⟩,⟨67645734912,0xffffff000000000000000000000000000000000000000000000000000000000000000000,0xf80000f80000f80000f80000f80000f80000f80000f80000f80000f80000f80000f80000,0x7ffff000000000000000000000000000000000000000000000000000000000000000000,0x7fffff80000f80000f80000f80000f80000f80000f80000f80000f80000f80000f80000,0,0,0⟩,⟨1090785345,0xffffff000000ffffff,0x88820088820088820088820088820088820088820088820088820088820088820088820,0xf777df000000f777df,0x88820088820088820088820088820088820088820088820088820f777df088820f777df,4096,0,4096⟩,⟨2181570690,0xffffff000000ffffff000000000000000000000000000000ffffff000000000000000000,0x1041001041001041001041001041001041001041001041001041001041001041001041,0xffefbe000000ffefbe000000000000000000000000000000ffefbe000000000000000000,0xffefbe001041ffefbe001041001041001041001041001041ffefbe001041001041001041,0,0,0⟩,⟨4363141380,0xffffff000000000000ffffff000000,0x112080112080112080112080112080112080112080112080112080112080112080112080,0xeedf7f000000000000eedf7f000000,0x112080112080112080112080112080112080112080eedf7f112080112080eedf7f112080,64,0,64⟩,⟨8726282760,0xffffff000000000000000000000000000000000000000000,0x220112220112220112220112220112220112220112220112220112220112220112220112,0xddfeed000000000000000000000000000000000000000000,0x220112220112220112220112ddfeed220112220112220112220112220112220112220112,0,0,0⟩,⟨17452565520,0xffffff000000000000000000000000000000,0x444204444204444204444204444204444204444204444204444204444204444204444204,0xbbbdfb000000000000000000000000000000,0x444204444204444204444204444204444204bbbdfb444204444204444204444204444204,1,0,1⟩,⟨34905131040,0xffffff000000ffffff000000ffffff000000000000000000000000000000000000,0x800408800408800408800408800408800408800408800408800408800408800408800408,0x7ffbf70000007ffbf70000007ffbf7000000000000000000000000000000000000,0x8004087ffbf78004087ffbf78004087ffbf7800408800408800408800408800408800408,0,0,0⟩]
abbrev fn_151 (k : ℕ) (s : St) : Bool := !noptF 68719476735 2728398277 65991078458 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_151 : List St := (inpw_151.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 12)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_151 : checkNode 68719476735 2728398277 65991078458 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 12 [(51266911215,12),(64356335355,12),(67628691390,12),(68719218687,12)] inpw_151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_151 : (rs_151).all (fn_151 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_151 (ball_cons sub_147 (ball_cons sub_148 (ball_cons sub_149 (ball_cons sub_150 (ball_nil))))) ok_151

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2728398277 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124710__k13_aux

namespace PEqualNP.Outside.V_meta_124710__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [12, 9]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [13, 5]⟩,
      ⟨GateOp.or, [15, 8]⟩,
      ⟨GateOp.or, [13, 17]⟩,
      ⟨GateOp.and, [7, 16]⟩,
      ⟨GateOp.or, [17, 10]⟩,
      ⟨GateOp.and, [14, 20]⟩,
      ⟨GateOp.or, [21, 11]⟩,
      ⟨GateOp.and, [18, 22]⟩,
      ⟨GateOp.or, [23, 19]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124710__k13.Wit

open PEqualNP.Outside.V_meta_124710__k13.Wit in
theorem PEqualNP.Outside.V_meta_124710__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124710__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
