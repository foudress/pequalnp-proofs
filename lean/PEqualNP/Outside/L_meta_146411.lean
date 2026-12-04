import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146411_aux

theorem PEqualNP.Outside.L_meta_146411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084988019184158856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146411_aux.witness, PEqualNP.Outside.L_meta_146411_aux.basis, by decide, ?_⟩
  decide +kernel
