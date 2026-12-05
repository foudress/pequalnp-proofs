import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150740_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150740_aux

theorem PEqualNP.Outside.L_meta_150740 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480054625697792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150740_aux.witness, PEqualNP.Outside.L_meta_150740_aux.basis, by decide, ?_⟩
  decide +kernel
