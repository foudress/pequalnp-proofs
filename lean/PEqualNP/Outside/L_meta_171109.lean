import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171109_aux

theorem PEqualNP.Outside.L_meta_171109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445617813025193899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171109_aux.witness, PEqualNP.Outside.L_meta_171109_aux.basis, by decide, ?_⟩
  decide +kernel
