import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168921_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168921_aux

theorem PEqualNP.Outside.L_meta_168921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3326522032690036736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168921_aux.witness, PEqualNP.Outside.L_meta_168921_aux.basis, by decide, ?_⟩
  decide +kernel
