import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147187_aux

theorem PEqualNP.Outside.L_meta_147187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229714759102297340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147187_aux.witness, PEqualNP.Outside.L_meta_147187_aux.basis, by decide, ?_⟩
  decide +kernel
