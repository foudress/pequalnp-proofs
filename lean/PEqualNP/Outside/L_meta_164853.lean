import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164853_aux

theorem PEqualNP.Outside.L_meta_164853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3422584832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164853_aux.witness, PEqualNP.Outside.L_meta_164853_aux.basis, by decide, ?_⟩
  decide +kernel
