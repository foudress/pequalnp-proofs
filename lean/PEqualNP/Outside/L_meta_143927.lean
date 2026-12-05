import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143927_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143927_aux

theorem PEqualNP.Outside.L_meta_143927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823560605535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143927_aux.witness, PEqualNP.Outside.L_meta_143927_aux.basis, by decide, ?_⟩
  decide +kernel
