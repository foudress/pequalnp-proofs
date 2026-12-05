import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145661_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [12, 13]⟩], 14⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145661_aux

theorem PEqualNP.Outside.L_meta_145661 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779282406536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_145661_aux.witness, PEqualNP.Outside.L_meta_145661_aux.basis, by decide, ?_⟩
  decide +kernel
