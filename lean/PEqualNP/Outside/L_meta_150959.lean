import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150959_aux

theorem PEqualNP.Outside.L_meta_150959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427653688000512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150959_aux.witness, PEqualNP.Outside.L_meta_150959_aux.basis, by decide, ?_⟩
  decide +kernel
