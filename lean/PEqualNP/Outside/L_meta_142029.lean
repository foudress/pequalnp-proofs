import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142029_aux

theorem PEqualNP.Outside.L_meta_142029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082229529030489075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142029_aux.witness, PEqualNP.Outside.L_meta_142029_aux.basis, by decide, ?_⟩
  decide +kernel
