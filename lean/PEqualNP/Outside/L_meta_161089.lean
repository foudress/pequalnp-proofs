import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161089_aux

theorem PEqualNP.Outside.L_meta_161089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966863709994753 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_161089_aux.witness, PEqualNP.Outside.L_meta_161089_aux.basis, by decide, ?_⟩
  decide +kernel
