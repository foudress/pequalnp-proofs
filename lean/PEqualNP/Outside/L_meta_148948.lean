import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148948_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148948_aux

theorem PEqualNP.Outside.L_meta_148948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069430509823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148948_aux.witness, PEqualNP.Outside.L_meta_148948_aux.basis, by decide, ?_⟩
  decide +kernel
