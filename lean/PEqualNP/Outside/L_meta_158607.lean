import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158607_aux

theorem PEqualNP.Outside.L_meta_158607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364526651940212495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158607_aux.witness, PEqualNP.Outside.L_meta_158607_aux.basis, by decide, ?_⟩
  decide +kernel
