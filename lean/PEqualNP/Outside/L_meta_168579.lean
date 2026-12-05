import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168579_aux

theorem PEqualNP.Outside.L_meta_168579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148315107631104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168579_aux.witness, PEqualNP.Outside.L_meta_168579_aux.basis, by decide, ?_⟩
  decide +kernel
