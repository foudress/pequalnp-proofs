import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150530_aux

theorem PEqualNP.Outside.L_meta_150530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076855997686961493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150530_aux.witness, PEqualNP.Outside.L_meta_150530_aux.basis, by decide, ?_⟩
  decide +kernel
