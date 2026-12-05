import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150916_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150916_aux

theorem PEqualNP.Outside.L_meta_150916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394382780891136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150916_aux.witness, PEqualNP.Outside.L_meta_150916_aux.basis, by decide, ?_⟩
  decide +kernel
