import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150997_aux

theorem PEqualNP.Outside.L_meta_150997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213826772451328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150997_aux.witness, PEqualNP.Outside.L_meta_150997_aux.basis, by decide, ?_⟩
  decide +kernel
