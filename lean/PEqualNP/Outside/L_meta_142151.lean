import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142151_aux

theorem PEqualNP.Outside.L_meta_142151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288071586132525056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142151_aux.witness, PEqualNP.Outside.L_meta_142151_aux.basis, by decide, ?_⟩
  decide +kernel
