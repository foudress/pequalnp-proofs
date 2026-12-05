import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156172_aux

theorem PEqualNP.Outside.L_meta_156172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783230309536085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156172_aux.witness, PEqualNP.Outside.L_meta_156172_aux.basis, by decide, ?_⟩
  decide +kernel
