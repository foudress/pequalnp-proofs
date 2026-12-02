import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6664

private def point (x : Fin 64) (i : Fin 6) : Bool := x.val.testBit i.val
private def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private theorem code_point : ∀ a : Fin 64, code (point a) = a.val := by decide +kernel

private def hits (c : Fin 6 → Fin 3) (x : Fin 64) : Prop :=
  ∀ i, c i = 2 ∨ c i = if point x i then 1 else 0

private def separates (table : Nat) (a b z : Fin 64) : Bool :=
  !table.testBit z.val && ((z.val ^^^ a.val) &&& (z.val ^^^ b.val) == 0)

private theorem hits_between {c : Fin 6 → Fin 3} {a b z : Fin 64}
    (ha : hits c a) (hb : hits c b) (hz : (z.val ^^^ a.val) &&& (z.val ^^^ b.val) = 0) : hits c z := by
  intro i
  have hbit := congrArg (fun n : Nat => n.testBit i.val) hz
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hbit
  have hd : point z i = point a i ∨ point z i = point b i := by
    change ((point z i ^^ point a i) && (point z i ^^ point b i)) = false at hbit
    cases hza : point z i <;> cases haa : point a i <;> cases hba : point b i <;>
      simp_all
  rcases hd with hd | hd
  · rw [hd]; exact ha i
  · rw [hd]; exact hb i

private theorem lower {table limit : Nat} {points : Array (Fin 64)} {exits : Array (Array (Fin 64))}
    (hl : limit < points.size)
    (hcheck : ∀ a b : Fin points.size,
      table.testBit points[a].val = true ∧
      (a = b ∨ separates table points[a] points[b] ((exits[a.val]?.getD #[])[b.val]?.getD 0) = true)) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ limit ∧ ∀ x : Fin 6 → Bool,
      table.testBit (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  classical
  rintro ⟨cover, hcard, hcover⟩
  have observe (a : Fin points.size) : ∃ c ∈ cover, hits c points[a] := by
    apply (hcover (point points[a])).mp
    rw [code_point]
    exact (hcheck a a).1
  let select (a : Fin points.size) : Fin 6 → Fin 3 := Classical.choose (observe a)
  have selected (a : Fin points.size) : select a ∈ cover ∧ hits (select a) points[a] :=
    Classical.choose_spec (observe a)
  have inj : Set.InjOn select (↑(Finset.univ : Finset (Fin points.size)) : Set (Fin points.size)) := by
    intro a _ b _ he
    rcases (hcheck a b).2 with hab | hz
    · exact hab
    · exfalso
      let z := (exits[a.val]?.getD #[])[b.val]?.getD 0
      change separates table points[a] points[b] z = true at hz
      simp only [separates, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hz
      have hb' := (selected b).2
      rw [← he] at hb'
      have hz' := (hcover (point z)).mpr
        ⟨select a, (selected a).1, hits_between (selected a).2 hb' hz.2⟩
      rw [code_point, hz.1] at hz'
      contradiction
  have hc : points.size ≤ cover.card := by
    simpa using Finset.card_le_card_of_injOn select (fun a _ => (selected a).1) inj
  exact (not_lt_of_ge (hc.trans hcard)) hl

end PEqualNP.Outside.L_lib_6664

theorem PEqualNP.Outside.L_lib_6664 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3584378722 : Nat) + (1161186237 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_6664.lower (table := 4987256916064683874) (points := #[1, 6, 10, 16, 21, 28, 31, 32, 35, 41, 46, 49, 50, 52, 56])
    (exits := #[#[0, 0, 0, 0, 17, 0, 3, 0, 3, 33, 0, 17, 0, 0, 0],
      #[0, 0, 2, 0, 4, 4, 7, 0, 2, 0, 38, 0, 2, 4, 0],
      #[0, 2, 0, 0, 0, 12, 11, 0, 2, 11, 42, 0, 2, 0, 42],
      #[0, 0, 0, 0, 17, 20, 17, 0, 0, 0, 0, 17, 48, 20, 48],
      #[17, 4, 0, 17, 0, 20, 29, 0, 3, 13, 4, 17, 17, 20, 17],
      #[0, 4, 12, 20, 20, 0, 29, 0, 0, 12, 12, 17, 20, 20, 60],
      #[3, 7, 11, 17, 29, 29, 0, 0, 3, 11, 15, 17, 19, 20, 25],
      #[0, 0, 0, 0, 0, 0, 0, 0, 33, 33, 38, 33, 48, 48, 48],
      #[3, 2, 2, 0, 3, 0, 3, 33, 0, 33, 38, 33, 51, 33, 33],
      #[33, 0, 11, 0, 13, 12, 11, 33, 33, 0, 42, 33, 33, 33, 57],
      #[0, 38, 42, 0, 4, 12, 15, 38, 38, 42, 0, 33, 38, 38, 42],
      #[17, 0, 0, 17, 17, 17, 17, 33, 33, 33, 33, 0, 48, 48, 48],
      #[0, 2, 2, 48, 17, 20, 19, 48, 51, 33, 38, 48, 0, 48, 48],
      #[0, 4, 0, 20, 20, 20, 20, 48, 33, 33, 38, 48, 48, 0, 48],
      #[0, 0, 42, 48, 17, 60, 25, 48, 33, 57, 42, 48, 48, 48, 0]])
    (by decide) (by decide +kernel)
