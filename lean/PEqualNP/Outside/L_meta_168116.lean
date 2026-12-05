import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168116_aux

theorem PEqualNP.Outside.L_meta_168116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072267366400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168116_aux.witness, PEqualNP.Outside.L_meta_168116_aux.basis, by decide, ?_⟩
  decide +kernel
