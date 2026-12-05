import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150357_aux

theorem PEqualNP.Outside.L_meta_150357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140901064495857664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150357_aux.witness, PEqualNP.Outside.L_meta_150357_aux.basis, by decide, ?_⟩
  decide +kernel
