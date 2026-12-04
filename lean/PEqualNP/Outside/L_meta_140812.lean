import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140812_aux

theorem PEqualNP.Outside.L_meta_140812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105675798371893248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140812_aux.witness, PEqualNP.Outside.L_meta_140812_aux.basis, by decide, ?_⟩
  decide +kernel
