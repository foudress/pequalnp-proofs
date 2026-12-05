import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150340_aux

theorem PEqualNP.Outside.L_meta_150340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987715677098344447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150340_aux.witness, PEqualNP.Outside.L_meta_150340_aux.basis, by decide, ?_⟩
  decide +kernel
