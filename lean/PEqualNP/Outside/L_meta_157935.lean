import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157935_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157935_aux

theorem PEqualNP.Outside.L_meta_157935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688448099111141376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157935_aux.witness, PEqualNP.Outside.L_meta_157935_aux.basis, by decide, ?_⟩
  decide +kernel
