import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168246_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168246_aux

theorem PEqualNP.Outside.L_meta_168246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974190597500502787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168246_aux.witness, PEqualNP.Outside.L_meta_168246_aux.basis, by decide, ?_⟩
  decide +kernel
