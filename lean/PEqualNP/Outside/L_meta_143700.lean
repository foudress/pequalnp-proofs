import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143700_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143700_aux

theorem PEqualNP.Outside.L_meta_143700 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519773337485311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143700_aux.witness, PEqualNP.Outside.L_meta_143700_aux.basis, by decide, ?_⟩
  decide +kernel
