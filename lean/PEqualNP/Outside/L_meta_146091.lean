import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146091_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146091_aux

theorem PEqualNP.Outside.L_meta_146091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (201326592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146091_aux.witness, PEqualNP.Outside.L_meta_146091_aux.basis, by decide, ?_⟩
  decide +kernel
