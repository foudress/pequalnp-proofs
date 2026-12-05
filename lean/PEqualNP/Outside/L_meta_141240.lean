import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141240_aux

theorem PEqualNP.Outside.L_meta_141240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060572004592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141240_aux.witness, PEqualNP.Outside.L_meta_141240_aux.basis, by decide, ?_⟩
  decide +kernel
