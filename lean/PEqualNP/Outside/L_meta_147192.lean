import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147192_aux

theorem PEqualNP.Outside.L_meta_147192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899648762707967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_147192_aux.witness, PEqualNP.Outside.L_meta_147192_aux.basis, by decide, ?_⟩
  decide +kernel
