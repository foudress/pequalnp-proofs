import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147385_aux

theorem PEqualNP.Outside.L_meta_147385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214579815423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147385_aux.witness, PEqualNP.Outside.L_meta_147385_aux.basis, by decide, ?_⟩
  decide +kernel
