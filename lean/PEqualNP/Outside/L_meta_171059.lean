import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171059_aux

theorem PEqualNP.Outside.L_meta_171059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157724244680970257 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171059_aux.witness, PEqualNP.Outside.L_meta_171059_aux.basis, by decide, ?_⟩
  decide +kernel
