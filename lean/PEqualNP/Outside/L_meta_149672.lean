import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149672_aux

theorem PEqualNP.Outside.L_meta_149672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003405444480768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149672_aux.witness, PEqualNP.Outside.L_meta_149672_aux.basis, by decide, ?_⟩
  decide +kernel
