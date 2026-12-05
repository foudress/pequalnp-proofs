import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145792_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [12, 5]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145792_aux

theorem PEqualNP.Outside.L_meta_145792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93750546137088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_145792_aux.witness, PEqualNP.Outside.L_meta_145792_aux.basis, by decide, ?_⟩
  decide +kernel
