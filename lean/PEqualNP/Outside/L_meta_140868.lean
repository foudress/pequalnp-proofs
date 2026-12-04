import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140868_aux

theorem PEqualNP.Outside.L_meta_140868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709223935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140868_aux.witness, PEqualNP.Outside.L_meta_140868_aux.basis, by decide, ?_⟩
  decide +kernel
