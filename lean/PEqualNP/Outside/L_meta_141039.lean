import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141039_aux

theorem PEqualNP.Outside.L_meta_141039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249087811584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_141039_aux.witness, PEqualNP.Outside.L_meta_141039_aux.basis, by decide, ?_⟩
  decide +kernel
