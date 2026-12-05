import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155737_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155737_aux

theorem PEqualNP.Outside.L_meta_155737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687917012143340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_155737_aux.witness, PEqualNP.Outside.L_meta_155737_aux.basis, by decide, ?_⟩
  decide +kernel
