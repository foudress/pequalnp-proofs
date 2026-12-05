import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141349_aux

theorem PEqualNP.Outside.L_meta_141349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442452409242353664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141349_aux.witness, PEqualNP.Outside.L_meta_141349_aux.basis, by decide, ?_⟩
  decide +kernel
