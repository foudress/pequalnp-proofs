import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142330_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142330_aux

theorem PEqualNP.Outside.L_meta_142330 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305843005455597567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142330_aux.witness, PEqualNP.Outside.L_meta_142330_aux.basis, by decide, ?_⟩
  decide +kernel
