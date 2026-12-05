import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165604_aux

theorem PEqualNP.Outside.L_meta_165604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388478139336556528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165604_aux.witness, PEqualNP.Outside.L_meta_165604_aux.basis, by decide, ?_⟩
  decide +kernel
