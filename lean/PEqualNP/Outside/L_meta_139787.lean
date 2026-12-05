import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139787_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139787_aux

theorem PEqualNP.Outside.L_meta_139787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510206461525934080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139787_aux.witness, PEqualNP.Outside.L_meta_139787_aux.basis, by decide, ?_⟩
  decide +kernel
