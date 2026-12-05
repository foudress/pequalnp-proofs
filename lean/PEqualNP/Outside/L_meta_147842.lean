import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147842_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147842_aux

theorem PEqualNP.Outside.L_meta_147842 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823560602897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147842_aux.witness, PEqualNP.Outside.L_meta_147842_aux.basis, by decide, ?_⟩
  decide +kernel
