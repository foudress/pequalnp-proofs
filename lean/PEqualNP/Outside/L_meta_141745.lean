import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141745_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141745_aux

theorem PEqualNP.Outside.L_meta_141745 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419969458022957056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141745_aux.witness, PEqualNP.Outside.L_meta_141745_aux.basis, by decide, ?_⟩
  decide +kernel
