import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143258_aux

theorem PEqualNP.Outside.L_meta_143258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637331200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143258_aux.witness, PEqualNP.Outside.L_meta_143258_aux.basis, by decide, ?_⟩
  decide +kernel
