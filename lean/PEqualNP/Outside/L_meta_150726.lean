import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150726_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150726_aux

theorem PEqualNP.Outside.L_meta_150726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635843976396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150726_aux.witness, PEqualNP.Outside.L_meta_150726_aux.basis, by decide, ?_⟩
  decide +kernel
